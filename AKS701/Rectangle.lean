import AKS701.Scatter
import AKS701.TwinFringe

/-! From boolean row tests to actual numerical error guarantees for
the keys held by a sorting network, in both directions. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {n q w k d t u : ℕ}
variable {L : Layout q w k} {xs : List (Row w)} {X : Matrix n q} {Y : Matrix n w}

def front (Y : Matrix n w) (v : Heights w) : Data n :=
  ∑ j, ((Y j).take (v j) : Data n)
def back (Y : Matrix n w) (v : Heights w) : Data n :=
  ∑ j, ((Y j).drop (v j) : Data n)

theorem back_low (h : ∀ j, Ordered (Y j)) (p : Input n) (b : ℕ) (v : Heights w) :
    low p b (back Y v) = misses (lows p b Y) v := by
  rw [back,low_sum]
  exact sum_congr rfl (fun i _ => (h i).drop_low p b _)

theorem front_high (h : ∀ j, Ordered (Y j)) (p : Input n) (b : ℕ)
    {v : Heights w} (hv : v ≤ heights Y) :
    high p b (front Y v) = misses v (lows p b Y) := by
  rw [front,high_sum]
  exact sum_congr rfl (fun i _ => (h i).take_high p b (hv i))

theorem split_at (Y : Matrix n w) (v : Heights w) : front Y v + back Y v = total Y := by
  rw [front,back,total,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by rw [Multiset.coe_add,List.take_append_drop])

def Errors (Y : Matrix n w) (B : ℝ) : Prop :=
  ∀ p b (v : Heights w), v ≤ heights Y → Balanced v →
    (low p b (back Y v):ℝ) ≤ B + ((low p b (total Y)-amount v:ℕ):ℝ) ∧
    (high p b (front Y v):ℝ) ≤ B + ((amount v-low p b (total Y):ℕ):ℝ)

/-- A shift charged to both directions: the local certificate pays
B + max(Δ, mismatch) in place of B + mismatch. -/
def ShiftErrors (Y : Matrix n w) (B Δ : ℝ) : Prop :=
  ∀ p b (v : Heights w), v ≤ heights Y → Balanced v →
    (low p b (back Y v):ℝ) ≤ B + max Δ ((low p b (total Y)-amount v:ℕ):ℝ) ∧
    (high p b (front Y v):ℝ) ≤ B + max Δ ((amount v-low p b (total Y):ℕ):ℝ)

theorem Errors.shift {B Δ : ℝ} (h : Errors Y B) : ShiftErrors Y B Δ := by
  intro p b v hv hb
  obtain ⟨h1,h2⟩ := h p b v hv hb
  exact ⟨h1.trans (add_le_add le_rfl (le_max_right _ _)),
    h2.trans (add_le_add le_rfl (le_max_right _ _))⟩

def Ends (Y : Matrix n w) (J : ℝ) (g : ℕ) : Prop :=
  ∀ p b (v : Heights w), v ≤ heights Y →
    ((low p b (total Y):ℝ) ≤ J → (∀ i, g ≤ v i) →
      (low p b (back Y v):ℝ) ≤ 0.0066*low p b (total Y)) ∧
    ((high p b (total Y):ℝ) ≤ J → (∀ i, v i+g ≤ (Y i).length) →
      (high p b (front Y v):ℝ) ≤ 0.0066*high p b (total Y))

theorem Dispatch.bulk {D : ℝ} (h : Dispatch L xs X Y t u) (hw : 0 < w)
    (ho : ∀ i, Ordered (X i)) (hg : Wide L D xs) : Errors Y (D*q + w/4) := by
  intro p b v hv hb
  rw [back_low h.ordered,front_high h.ordered p b hv,total_low]
  exact bulk_errors hw hg (u := lows p b Y) ⟨_,h.matches ho p b⟩ hb

/-- Complement of the tested low keys. Each output column has the
same padded height, even when the counts of real keys differ. -/
theorem reverse_matches {r : Heights q} {v : Heights w} (he : Matches L xs r v)
    (hfit : ∀ j, v j ≤ xs.length) :
    Matches L.flip xs.reverse (fun i => xs.length*k-r i) (fun j => xs.length-v j) := by
  intro S
  have hx : count L.flip xs.reverse (fun i => xs.length*k-r i) S + count L xs r S =
      (xs.length:ℝ)*S.card := by
    rw [count,count,← sum_add_distrib,← conservation L S xs]
    apply sum_congr rfl
    intro i _
    unfold selected
    rw [word_flip,← word_length L xs i,← List.reverse_drop,mass_reverse,
      add_comm,← mass_append,List.take_append_drop]
  have hv : part (fun j => xs.length-v j) S + part v S = S.card*xs.length := by
    rw [part,part,← sum_add_distrib]
    simp [Nat.sub_add_cancel (hfit _)]
  have hv' : (part (fun j => xs.length-v j) S:ℝ) + part v S = S.card*(xs.length:ℝ) :=
    by exact_mod_cast hv
  rw [he] at hx
  linarith

theorem start_rectangle (hq : 0 < q) (hX : Rect X (2^25)) (t : ℕ) :
    ∃ Y : Matrix n q, Rect Y (2^25) ∧ Errors Y (4200.25*q) ∧
      Build (stamp t (total X)) (stamp (t+A 25) (total Y)) := by
  obtain ⟨xs,hxs,hg⟩ := fixed_start hq
  have hX' : Rect X (xs.length*1) := by simpa [hxs]
  obtain ⟨Y,h,hY⟩ := sort_columns (plain q) xs hX' hq (by decide) hxs.le t
  refine ⟨Y,hxs ▸ hY,?_,h.build hX'⟩
  rw [show 4200.25*(q:ℝ) = 4200*q+q/4 by ring]
  exact h.bulk hq hX.sorted hg

end
end AKS701.Circuit
