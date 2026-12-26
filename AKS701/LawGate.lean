import AKS701.LawPairs
import AKS701.WaveCore

/-! A convenient interface to the live-wire calculus, with arbitrary
finite port labels. A Net comes with a circuit on every packet of
symbolic rank signals, not just a map of binary vectors. -/
namespace AKS701.Law
open Finset Real Circuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {n k l : ℕ}

def delta (a b : Bool) : ℝ := if a = b then 0 else 1
def ham (x y : Bits A) : ℝ := ∑ i, delta (x i) (y i)
theorem delta_nonneg (a b : Bool) : 0 ≤ delta a b := by unfold delta; split <;> norm_num
theorem delta_le (a b : Bool) : delta a b ≤ 1 := by unfold delta; split <;> norm_num
theorem ham_nonneg (x y : Bits A) : 0 ≤ ham x y := sum_nonneg (fun _ _ => delta_nonneg _ _)
theorem ham_le (x y : Bits A) : ham x y ≤ N A := by
  apply (sum_le_sum (s := univ) (fun i _ => delta_le (x i) (y i))).trans
  simp [N]
theorem ham_tri (x y z : Bits A) : ham x z ≤ ham x y + ham y z := by
  unfold ham; rw [← sum_add_distrib]
  apply sum_le_sum; intro i _
  by_cases h : x i = y i
  · simp [h,delta]
  · rw [show delta (x i) (y i) = 1 from if_neg h]
    exact (delta_le _ _).trans (le_add_of_nonneg_right (delta_nonneg _ _))
theorem ham_comm (x y : Bits A) : ham x y = ham y x := by simp [ham,delta,eq_comm]
theorem ham_map (x y : Bits A) (e : B ≃ A) : ham (x ∘ e) (y ∘ e) = ham x y :=
  Equiv.sum_comp e (fun i => delta (x i) (y i))

theorem ham_mono {x y : Bits A} (h : x ≤ y) : ham x y = (num y:ℝ) - num x := by
  rw [ham,num_sum,num_sum,← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  have he := h i
  revert he
  generalize x i = a, y i = b
  cases a <;> cases b <;> norm_num [delta]

theorem ham_inf (x y : Bits A) : ham (x ⊓ y) x + ham (x ⊓ y) y = ham x y := by
  unfold ham; rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  simp only [Pi.inf_apply]
  cases x i <;> cases y i <;> norm_num [delta]

theorem ham_join (x y w z : Bits A) : ham (join x y) (join w z) = ham x w+ham y z := by
  rw [ham,sum_two]; rfl

def bagOf (x : A → Key n) : Data n := ∑ i, ({x i}:Data n)
def readBits (x : A → Key n) (p : Input n) (r : ℕ) : Bits A := fun i => test p r ↑(x i)

structure Net (k : ℕ) (f : Bits A → Bits B) : Prop where
  mono : Monotone f
  conserve : ∀ x, (num (f x):ℝ) = num x
  build : ∀ {n : ℕ} (x : A → Key n) (s : ℕ), ∃ y : B → Key n,
    Build (stamp s (bagOf x)) (stamp (s+k) (bagOf y)) ∧
    ∀ p r, readBits y p r = f (readBits x p r)

namespace Net
variable {f : Bits A → Bits B} {g : Bits B → Bits C}

theorem nonexp (h : Net k f) (x y : Bits A) : ham (f x) (f y) ≤ ham x y := by
  apply (ham_tri _ (f (x ⊓ y)) _).trans
  rw [ham_comm (f x),ham_mono (h.mono inf_le_left),ham_mono (h.mono inf_le_right),
    h.conserve,h.conserve,h.conserve,← ham_inf x y,ham_mono inf_le_left,ham_mono inf_le_right]

theorem seq (hf : Net k f) (hg : Net l g) : Net (k+l) (g ∘ f) := by
  refine ⟨hg.mono.comp hf.mono,fun x => (hg.conserve _).trans (hf.conserve _),?_⟩
  intro n x s
  obtain ⟨y,hy,hm⟩ := hf.build x s
  obtain ⟨z,hz,ht⟩ := hg.build y (s+k)
  rw [add_assoc] at hz
  exact ⟨z,hy.trans hz,fun p r => by rw [ht,hm]; rfl⟩

theorem reindex (e : B ≃ A) : Net 0 (fun x : Bits A => x ∘ e) := by
  refine ⟨fun _ _ h i => h (e i),fun x => by rw [num_map],?_⟩
  intro n x s
  refine ⟨x ∘ e,?_,fun _ _ => rfl⟩
  have he : bagOf (x ∘ e) = bagOf x := Equiv.sum_comp e (fun i => ({x i}:Data n))
  rw [he,Nat.add_zero]; exact .refl _

theorem identity (A : Type) [Fintype A] (k : ℕ) : Net k (id : Bits A → Bits A) :=
  ⟨monotone_id,fun _ => rfl,fun x _ => ⟨x,.later _ (Nat.le_add_right _ _),fun _ _ => rfl⟩⟩

theorem pre (hf : Net k f) (e : A ≃ C) : Net k (fun x : Bits C => f (x ∘ e)) := by
  simpa only [zero_add,Function.comp_def] using (reindex e).seq hf
theorem post (hf : Net k f) (e : C ≃ B) : Net k (fun x => f x ∘ e) := by
  simpa only [add_zero,Function.comp_def] using hf.seq (reindex e)

theorem compare (A : Type) [Fintype A] : Net 1 (pair (A := A)) := by
  refine ⟨?_,fun x => by rw [pair,num_join,side_count],?_⟩
  · intro x y h i
    rcases i with ⟨_|_,i⟩
    · exact min_le_min (h _) (h _)
    · exact max_le_max (h _) (h _)
  · intro n x s
    let y : Bool × A → Key n := fun i => if i.1 then x (false,i.2) ⊔ x (true,i.2)
      else x (false,i.2) ⊓ x (true,i.2)
    refine ⟨y,?_,?_⟩
    · rw [bagOf,bagOf,sum_two,sum_two,← sum_add_distrib,← sum_add_distrib]
      apply Build.collect; intro i _
      rw [stamp_add,stamp_add,stamp_one,stamp_one,stamp_one,stamp_one]
      exact Build.compare _ _ _
    · intro p r
      funext ⟨b,i⟩
      cases b
      · simp only [readBits,pair,join,y,lo,Bool.false_eq_true,↓reduceIte]
        rw [WithTop.coe_inf,test_inf]
      · simp only [readBits,pair,join,y,hi,↓reduceIte]
        rw [WithTop.coe_sup,test_sup]

theorem parallel {g : Bits A → Bits B} (hf : Net k f) (hg : Net k g) :
    Net k (fun x : Duo A => join (f (side x false)) (g (side x true))) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h i
    rcases i with ⟨_|_,i⟩
    · exact hf.mono (show side x false ≤ side y false from fun i => h _) i
    · exact hg.mono (show side x true ≤ side y true from fun i => h _) i
  · intro x
    rw [num_join,hf.conserve,hg.conserve,← num_join]
    exact congrArg (fun y => (num y:ℝ)) ((halves A).left_inv x)
  · intro n x s
    obtain ⟨y,hy,hm⟩ := hf.build (fun i => x (false,i)) s
    obtain ⟨z,hz,ht⟩ := hg.build (fun i => x (true,i)) s
    refine ⟨fun i => if i.1 then z i.2 else y i.2,?_,?_⟩
    · rw [bagOf,bagOf,sum_two,sum_two,stamp_add,stamp_add]
      exact hy.join hz
    · intro p r
      funext ⟨b,i⟩
      cases b
      · exact congrFun (hm p r) i
      · exact congrFun (ht p r) i

end Net
end
end AKS701.Law
