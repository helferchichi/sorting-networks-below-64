import AKS701.WaveRepair

/-! Conversion between binary position sets and actual packets of rank
signals. Taking from consecutive packets cannot silently duplicate wires. -/
namespace AKS701.Wave
open Circuit Finset
noncomputable section
set_option maxHeartbeats 900000
variable {Z : Param} {m n j c F : ℕ}

def sectionOf (x : Fin m → Key n) (s : Positions m) : Data n := ∑ i ∈ s, ({x i} : Data n)
def mask (p : Input n) (b : ℕ) (x : Fin m → Key n) :=
  univ.filter (fun i => (x i p).val < b)

theorem section_before (x : Fin m → Key n) (hj : j ≤ m) :
    (↑((List.ofFn x).take j) : Data n) = sectionOf x (before m j) := by
  have h := telescope (fun a => (↑((List.ofFn x).take a) : Data n)) (fun i => ({x i}:Data n))
    (fun i => by
      dsimp only
      rw [List.take_succ_eq_append_getElem (by simp : i.val < (List.ofFn x).length),
        List.getElem_ofFn]
      rfl) hj
  simpa only [List.take_zero,Multiset.coe_nil,zero_add,sectionOf] using h.symm

theorem section_all (x : Fin m → Key n) : (↑(List.ofFn x) : Data n) = sectionOf x univ := by
  simpa only [before_full,List.take_of_length_le (by simp : (List.ofFn x).length ≤ m)] using
    section_before x (j := m) le_rfl

theorem section_after (x : Fin m → Key n) (hj : j ≤ m) :
    (↑((List.ofFn x).drop j) : Data n) = sectionOf x (after m j) := by
  apply add_left_cancel (a := (↑((List.ofFn x).take j) : Data n))
  rw [Multiset.coe_add,List.take_append_drop,section_all,section_before x hj]
  exact (before_after (fun i => ({x i}:Data n)) j).symm

theorem section_inner (x : Fin m → Key n) (hf : 2*F ≤ m) :
    (↑(middle (List.ofFn x) F) : Data n) = sectionOf x (inner m F) := by
  have he : before m F ∪ inner m F = before m (m-F) := by
    ext i
    simp only [mem_union,mem_inner,before,mem_filter,mem_univ,true_and]; omega
  have hd : Disjoint (before m F) (inner m F) := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact (mem_inner i |>.mp hi').1.not_gt (mem_filter.mp hi).2
  apply add_left_cancel (a := (↑((List.ofFn x).take F) : Data n))
  rw [middle,piece,Multiset.coe_add,← List.take_add,List.length_ofFn,
    show F+(m-2*F) = m-F by omega,section_before _ (by omega : m-F ≤ m),
    section_before _ (by omega : F ≤ m),← he]
  exact sum_union hd

theorem low_section (p : Input n) (b : ℕ) (x : Fin m → Key n) (s : Positions m) :
    low p b (sectionOf x s) = #(mask p b x ∩ s) := by
  rw [sectionOf,low_sum]
  simp only [low_single,sum_boole,Nat.cast_id]
  congr 1; ext; simp [mask,and_comm]

theorem high_section (p : Input n) (b : ℕ) (x : Fin m → Key n) (s : Positions m) :
    high p b (sectionOf x s) = #((mask p b x)ᶜ ∩ s) := by
  rw [sectionOf,high_sum]
  simp only [high_single,sum_boole,Nat.cast_id]
  congr 1; ext; simp [mask,and_comm]

theorem full_low (p : Input n) (b : ℕ) (x : Fin m → Key n) :
    low p b (List.ofFn x) = #(mask p b x) := by
  rw [section_all,low_section,inter_univ]

theorem full_high (p : Input n) (b : ℕ) (x : Fin m → Key n) :
    high p b (List.ofFn x) = #(mask p b x)ᶜ := by
  rw [section_all,high_section,inter_univ]

theorem wrong_mask (p : Input n) (b : ℕ) (x : Fin m → Key n) :
    E p b (List.ofFn x) = wrong (mask p b x) := by
  have hj : #(mask p b x) ≤ m := by simpa using card_le_univ (mask p b x)
  rw [E,full_low,section_after x hj,low_section]; rfl

theorem Fixed.transfer {S : ComparatorNetwork m} {e : Equiv.Perm (Fin m)}
    (h : Fixed Z c F (pattern S e)) (x y : Fin m → Key n) (hf : 2*F ≤ m)
    (he : ∀ p b, mask p b y = pattern S e (mask p b x)) :
    Local Z c F (List.ofFn y) := by
  constructor
  · intro p b; rw [wrong_mask,he]; exact h.bulk _
  intro hF p b
  rw [full_low,full_high,section_inner y hf,low_section,high_section,he]
  have hh : #(pattern S e (mask p b x))ᶜ = #(mask p b x)ᶜ := by
    rw [card_compl,card_compl,pattern_card]
  rw [hh,pattern_card]
  constructor
  · intro hs; exact (h.ends hF _ hs).1
  · intro hs
    have ht := (h.ends hF _ hs).2
    simpa only [trim,dual,compl_compl] using ht
end
end AKS701.Wave
