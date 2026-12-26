import AKS701.TwoOrbit

/-! Exact protected fractions and a rational lower bound on the reward.
The bound is zero when the corresponding color has no wires. -/
namespace AKS701.Law.Two
open Real Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {r p d : ℝ}

theorem price_le (hd : 0 ≤ d) (hp : d ≤ p) (hr : valid r)
    (he : (p+d)*r = p-d) : price p d ≤ factorLog r := by
  have h₀ := hr.1
  rcases (hd.trans hp).eq_or_lt with hz|hz
  · have hdz : d = 0 := by linarith
    rw [price,hdz,mul_zero,zero_div,factorLog]
    exact log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith [hr.2]))
  have ht : 0 < 2*p+d := by positivity
  let z := d/(2*p+d)
  have h₁ : 0 ≤ z := div_nonneg hd ht.le
  have h₂ : z < 1 := (div_lt_one ht).mpr (by linarith)
  have h₃ : 2/(1+r) = (1+z)/(1-z) := by
    rw [div_eq_div_iff (by positivity) (by linarith)]
    unfold z; field_simp; linarith only [he]
  rw [factorLog,h₃]
  have hh := sum_range_le_log_div h₁ h₂ 1
  norm_num [sum_range_succ] at hh
  rw [show price p d = 2*z by unfold price z; ring]
  linarith only [hh]

def share (b : Bool) (x : Bits A) := if b then dens x else 1-dens x
theorem share_count (b : Bool) (x : Bits A) :
    N A*share b x = (#{i | x i = b} : ℝ) := by
  cases b
  · have h : #{i | x i = true}+#{i | x i = false} = Fintype.card A := by
      simpa using card_filter_add_card_filter_not (s := univ) (fun i => x i = true)
    change N A*(1-dens x) = _
    rw [mul_sub,mul_one,dens_eq]
    unfold N num marks
    exact sub_eq_of_eq_add' (by exact_mod_cast h.symm)
  · exact dens_eq x

theorem frac_eq (b : Bool) (x y : Bits A) (h : ∀ i, y i = b → x i = b) :
    share b x * frac b x y = share b y := by
  have hn : N (Pins b x) = N A * share b x := by
    rw [share_count,N,Fintype.card_subtype]
  have ht : num (paint b x y) = #{i | y i = b} := by
    apply card_bij (fun i _ => i.val)
    · intro i hi; simpa [paint] using hi
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      have hy := (mem_filter.mp hi).2
      exact ⟨⟨i,h i hy⟩,by simp [paint,hy],rfl⟩
  apply mul_left_cancel₀ (Npos A).ne'
  rw [← mul_assoc,← hn,frac,dens_eq,ht,share_count]

theorem upper_price (x : Duo A) :
    price (dens x) (spread x) ≤ factorLog (frac true (hi x) (lo x)) := by
  apply price_le (split_ok x).1 (split_ok x).2.1 (dens_valid _)
  have hf := frac_eq true (hi x) (lo x) (by
    intro i h
    have ht : lo x i ≤ hi x i := (min_le_left _ _).trans (le_max_left _ _)
    rw [h] at ht
    exact le_antisymm (by simp) ht)
  simpa only [share,if_true,(side_dens x).1,(side_dens x).2] using hf

theorem lower_price (x : Duo A) :
    price (1-dens x) (spread x) ≤ factorLog (frac false (lo x) (hi x)) := by
  apply price_le (split_ok x).1 (split_ok x).2.2 (dens_valid _)
  have hf := frac_eq false (lo x) (hi x) (by
    intro i h
    have ht : lo x i ≤ hi x i := (min_le_left _ _).trans (le_max_left _ _)
    rw [h] at ht
    exact le_antisymm ht (by simp))
  simp only [share,Bool.false_eq_true,↓reduceIte,(side_dens x).1,(side_dens x).2] at hf
  unfold frac at hf
  linarith only [hf]
end
end AKS701.Law.Two
