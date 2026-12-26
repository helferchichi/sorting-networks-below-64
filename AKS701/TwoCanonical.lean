import AKS701.TwoOrbit

/-! A minimum over compatible low/high words. Each allowed exchange
strictly decreases the objective. In particular, one representative
simultaneously satisfies BOTH blocking tests, even if two suggested
exchanges would interfere with one another. -/
namespace AKS701.Law.Two
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
variable {C E : Bits A → ℝ} {bad : Bool → Bits A → Finset A}

def same (C E : Bits A → ℝ) (u : Equiv.Perm A) (x y : Bits A) :=
  num y = num x ∧ C (y ∘ u) = C (x ∘ u) ∧ E (y ∘ u) = E (x ∘ u)

theorem same.trans {u : Equiv.Perm A} {x y z : Bits A}
    (hx : same C E u x y) (hy : same C E u y z) : same C E u x z :=
  ⟨hy.1.trans hx.1,hy.2.1.trans hx.2.1,hy.2.2.trans hx.2.2⟩

theorem Swaps.repair (S : Swaps C E bad) (b : Bool) {x y : Bits A} {u : Equiv.Perm A}
    (h : ∀ j, y j = b → x j = b) (hn : ¬ held bad b x y u) :
    ∃ z, same C E u x z ∧ #(bad b (z ∘ u)) < #(bad b (x ∘ u)) ∧ ∀ j, y j = b → z j = b := by
  unfold held at hn
  push Not at hn
  obtain ⟨i,hi,hny⟩ := hn
  obtain ⟨w,hw,hc,he,hl,hj⟩ := S.step b (x ∘ u) i hi
  let z := w ∘ u.symm
  have hz : z ∘ u = w := by funext j; simp [z]
  refine ⟨z,?_,by rw [hz]; exact hl,?_⟩
  · unfold same
    rw [hz]
    exact ⟨(num_map w u.symm).trans (hw.trans (num_map x u)),hc,he⟩
  intro j hy
  have hne : u.symm j ≠ i := by
    intro h'
    have heq : j = u i := by rw [← h',Equiv.apply_symm_apply]
    exact hny (heq ▸ hy)
  exact hj _ hne (by simpa using h j hy)

def canonical (bad : Bool → Bits A → Finset A) (u v : Equiv.Perm A) (x : Duo A) :=
  held bad false (lo x) (hi x) u ∧ held bad true (hi x) (lo x) v

def lifted (C E : Bits A → ℝ) (u v : Equiv.Perm A) (x : Duo A) :=
  branch C u v x + charge (dens x) (spread x) (E (lo x ∘ u)) (E (hi x ∘ v))/2

theorem same_value (u v : Equiv.Perm A) {x y : Duo A}
    (hl : same C E u (lo x) (lo y)) (hr : same C E v (hi x) (hi y)) :
    dens y = dens x ∧ spread y = spread x ∧ lifted C E u v y = lifted C E u v x := by
  obtain ⟨hp,hd⟩ := density_congr hl.1 hr.1
  exact ⟨hp,hd,by simp only [lifted,branch,hp,hd,hl.2.1,hr.2.1,hl.2.2,hr.2.2]⟩

theorem lohi (x : Duo A) : lo x ≤ hi x := fun _ => (min_le_left _ _).trans (le_max_left _ _)
theorem sorted_pair {x y : Bits A} (h : x ≤ y) : lo (join x y) = x ∧ hi (join x y) = y :=
  ⟨funext (fun i => min_eq_left (h i)),funext (fun i => max_eq_right (h i))⟩

theorem Swaps.representative (S : Swaps C E bad) (u v : Equiv.Perm A) (x : Duo A) :
    ∃ y, canonical bad u v y ∧ dens y = dens x ∧ spread y = spread x ∧
      lifted C E u v y = lifted C E u v x := by
  let P := fun y => same C E u (lo x) (lo y) ∧ same C E v (hi x) (hi y)
  let F := univ.filter P
  let rank := fun y => #(bad false (lo y ∘ u)) + #(bad true (hi y ∘ v))
  have hx : x ∈ F := by simp [F,P,same]
  obtain ⟨y,hy,hmin⟩ := exists_min_image F rank ⟨x,hx⟩
  have h := (mem_filter.mp hy).2
  refine ⟨y,?_,same_value u v h.1 h.2⟩
  constructor
  · by_contra hn
    have ha : ∀ i, hi y i = false → lo y i = false := by
      intro i hi'; exact le_antisymm ((lohi y i).trans hi'.le) (by simp)
    obtain ⟨z,hz,hl,hb⟩ := S.repair false ha hn
    have hle : z ≤ hi y := by
      intro i; cases hh : hi y i
      · exact (hb i hh).le
      · simp
    obtain ⟨hs,ht⟩ := sorted_pair hle
    have hh : join z (hi y) ∈ F :=
      mem_filter.mpr ⟨mem_univ _,by unfold P; rw [hs,ht]; exact ⟨h.1.trans hz,h.2⟩⟩
    have hm := hmin _ hh
    unfold rank at hm; rw [hs,ht] at hm; omega
  · by_contra hn
    have ha : ∀ i, lo y i = true → hi y i = true := by
      intro i hi'; exact le_antisymm (by simp) (hi'.ge.trans (lohi y i))
    obtain ⟨z,hz,hl,hb⟩ := S.repair true ha hn
    have hle : lo y ≤ z := by
      intro i; cases hh : lo y i
      · simp
      · exact (hb i hh).ge
    obtain ⟨hs,ht⟩ := sorted_pair hle
    have hh : join (lo y) z ∈ F :=
      mem_filter.mpr ⟨mem_univ _,by unfold P; rw [hs,ht]; exact ⟨h.1,h.2.trans hz⟩⟩
    have hm := hmin _ hh
    unfold rank at hm; rw [hs,ht] at hm; omega

def selected (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A)
    (u v : Equiv.Perm A) (x : Duo A) :=
  if canonical bad u v x then wtC (lifted C E u v) x else 0
def tilted (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A) (u v : Equiv.Perm A) :=
  ∑ x, selected C E bad u v x

theorem Swaps.multiplicity (S : Swaps C E bad) (u v : Equiv.Perm A) (x : Duo A) :
    exp (N (Bool × A)*(lifted C E u v x + spread x*log 2 - H (dens x))) ≤ tilted C E bad u v := by
  obtain ⟨y,hy,hp,hd,hc⟩ := S.representative u v x
  let f := selected C E bad u v
  have he (z : Bits (Mixed y)) : f (orient y z) = wtC (lifted C E u v) x := by
    obtain ⟨hl,hr⟩ := orient_pair y z
    have ho : canonical bad u v (orient y z) := by rw [canonical,hl,hr]; exact hy
    obtain ⟨h₁,h₂⟩ := density_congr (congrArg num hl) (congrArg num hr)
    simp only [f,selected,if_pos ho,wtC]
    have h₃ : lifted C E u v (orient y z) = lifted C E u v y := by
      simp only [lifted,branch,hl,hr,h₁,h₂]
    rw [h₃,hc,h₁,hp]
  have hs : (∑ z, f (orient y z)) ≤ tilted C E bad u v := by
    rw [← sum_image (orient_inj y).injOn]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    unfold f selected wtC; split <;> positivity
  simp only [he,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat] at hs
  apply le_trans _ hs
  have hq : exp (↑(num (diff y))*log 2) = 2^(num (diff y)) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  change _ ≤ 2^(num (diff y))*wtC (lifted C E u v) x
  rw [← hq,wtC,← exp_add,Ntwo,← hd]
  exact le_of_eq (congrArg exp (by linear_combination log 2 * diff_dens y))
end
end AKS701.Law.Two
