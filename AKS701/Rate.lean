import AKS701.Walk
import AKS701.Numerics
import AKS.Chvatal.Lemma62Ratio

/-!
# All-density witness rates

This variant uses rational supporting lines. It charges the looser
choose(N,k) ≤ (eN/k)^k, so no estimate of the central binomial atom
is needed. The positive intercept in the large-set regime pays for it.
-/
namespace AKS701.Rate
open Real Walk Numeric
noncomputable section
set_option maxHeartbeats 1600000

def drift (p : ℝ) := 0.0308 + 1.10022*(p-0.025)
def charge (p : ℝ) := 2*p*(1-log p)
def loss (p : ℝ) := if p ≤ 0.002 then 90*p else 0.8*p+0.024
def tilt (p : ℝ) := log (0.0049/p)/2
def bigTarget (p : ℝ) := 934*p - 732*(drift p-0.0049)

variable {p : ℝ}

theorem drift_bounds (hl : 0.002 ≤ p) (hu : p ≤ 0.781) :
    0.0049 ≤ drift p ∧ p < drift p ∧ drift p ≤ 1 := by
  unfold drift
  constructor
  · linarith
  constructor <;> linarith

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x/y - 1) := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

theorem charge_upper (hp : 0 < p) :
    charge p ≤ 2*(3.69*p + 0.025) := by
  have h := log_tangent (inv_pos.mpr hp) (by norm_num : (0:ℝ) < 40)
  rw [log_inv] at h
  have hk : log 40 ≤ 3.69 := (log_le_iff_le_exp (by norm_num)).mpr lowerForty
  have hm := mul_le_mul_of_nonneg_left h hp.le
  unfold charge
  have he : p*(p⁻¹ / 40) = 0.025 := by field_simp; norm_num
  linarith [mul_le_mul_of_nonneg_left hk hp.le]

theorem denom (hp : 0 ≤ p) :
    0.0006438 ≤ delta 0.2 (drift p) p := by
  have hA := tangent (0.2*drift p) (0.2*0.0308)
  have hpos : 0 ≤ 1 + (0.2*drift p - 0.2*0.0308) := by unfold drift; linarith
  have h := (mul_le_mul_of_nonneg_right lowerA hpos).trans hA
  unfold delta
  unfold drift at *
  linarith [mul_le_mul_of_nonneg_left upperC hp]

def majorant (p : ℝ) := p*0.22140276 + 1 - 1.00501252*(1 + (0.2*p-0.2*0.025))

theorem ratio_upper (hp : 0 ≤ p) :
    ratio 0.2 (drift p) p ≤ 1 + majorant p / 0.0006438 := by
  have hd := denom hp
  have hpos : 0 < delta 0.2 (drift p) p := by linarith
  have hB := tangent (0.2*p) (0.2*0.025)
  have h := (mul_le_mul_of_nonneg_right lowerB
    (by linarith : 0 ≤ 1 + (0.2*p-0.2*0.025))).trans hB
  have hn : 0 ≤ majorant p := by unfold majorant; linarith
  have hm : exp (0.2*drift p)-exp (0.2*p) ≤ delta 0.2 (drift p) p + majorant p := by
    unfold delta majorant
    linarith [mul_le_mul_of_nonneg_left upperC hp]
  unfold ratio
  apply (div_le_div_of_nonneg_right hm hpos.le).trans
  rw [add_div,div_self hpos.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hn (by norm_num) hd)

theorem large_gap (hl : 0.002 ≤ p) (hu : p ≤ 0.781) :
    charge p + log (ratio 0.2 (drift p) p) + (0.8*p + 0.024) ≤ 0.2 * bigTarget p := by
  have hp : 0 < p := by linarith
  have hd : 0 < delta 0.2 (drift p) p := by linarith [denom hp.le]
  have hx : 0 < ratio 0.2 (drift p) p := by
    apply div_pos _ hd
    exact sub_pos.mpr (exp_lt_exp.mpr (by linarith [(drift_bounds hl hu).2.1]))
  have ht := log_tangent hx (by norm_num : (0:ℝ) < 1.81)
  have hk : log 1.81 ≤ 0.594 := (log_le_iff_le_exp (by norm_num)).mpr lowerK
  have hm := ratio_upper hp.le
  unfold majorant at hm
  have div1 (x : ℝ) : x/1.81 = (100/181)*x := by
    rw [div_eq_mul_inv, mul_comm x]; norm_num
  have div2 (x : ℝ) : x/0.0006438 = (10000000/6438)*x := by
    rw [div_eq_mul_inv, mul_comm x]; norm_num
  rw [div1] at ht
  rw [div2] at hm
  unfold bigTarget
  unfold drift at ht hm ⊢
  linarith only [hp,ht,hk,hm,charge_upper hp]

theorem div_eps (x : ℝ) : x/0.0049 = (10000/49)*x := by
  rw [div_eq_mul_inv, mul_comm x]; norm_num

theorem tilt_lower (hp : 0 < p) (hu : p ≤ 0.002) :
    0.89 ≤ 2 * tilt p := by
  unfold tilt
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (le_log_iff_exp_le (by positivity)).mpr
  apply upperSmall.trans
  rw [le_div_iff₀ hp]; linarith

theorem tilt_exp (hp : 0 < p) : exp (2*tilt p) = 0.0049/p := by
  unfold tilt
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (by positivity)]

theorem cramer (hp : 0 < p) :
    1-p + p*exp (2*tilt p) ≤ exp (2*tilt p*0.0049) := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < p / (0.0049:ℝ))
  have he : log (p/0.0049) = -(2*tilt p) := by
    unfold tilt
    rw [log_div hp.ne' (by norm_num), log_div (by norm_num) hp.ne']
    ring
  rw [he,div_eps] at h
  rw [tilt_exp hp,mul_div_cancel₀ _ hp.ne']
  linarith [add_one_le_exp (2*tilt p*0.0049)]

theorem small_gap (hp : 0 < p) (hu : p ≤ 0.002) :
    charge p + (p/0.0049)^2 + 90*p ≤ tilt p * (434*p) := by
  have hw := tilt_lower hp hu
  have he : -6 ≤ log (0.0049:ℝ) := by
    have h : log ((0.0049:ℝ)⁻¹) ≤ 6 :=
      (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) lowerInv)
    rw [log_inv] at h
    linarith
  have he' : log p = log 0.0049 - 2*tilt p := by
    unfold tilt
    rw [log_div (by norm_num) hp.ne']
    ring
  unfold charge
  rw [he', div_eps]
  nlinarith [mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_left hu hp.le]

theorem small_mgf (hp : 0 < p) (hu : p ≤ 0.002) (n : ℕ) :
    E p 0.0049 n (excess (tilt p) (500*0.0049)) ≤ exp ((p/0.0049)^2) := by
  have ht : 0 ≤ tilt p := by linarith [tilt_lower hp hu]
  apply (small ⟨hp.le,by linarith⟩ ht (cramer hp) _ _).trans
  have h : exp (-(2*tilt p*(500*0.0049))) ≤ (p/0.0049)^2 := by
    calc
      _ ≤ exp (-(2*tilt p) + -(2*tilt p)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_neg,tilt_exp hp,inv_div, sq]
  linarith [add_one_le_exp ((p/0.0049)^2)]

theorem large_mgf (hl : 0.002 ≤ p) (hu : p ≤ 0.781) (n : ℕ) :
    E p (drift p) n (fun x => exp (0.2*x)) ≤
      exp (0.2*bigTarget p - charge p - (0.8*p+0.024)) := by
  have hp : Prob p := ⟨by linarith,by linarith⟩
  have hd : 0 < delta 0.2 (drift p) p := by linarith [denom hp.1]
  apply (large hp (by norm_num) (drift_bounds hl hu).2.1.le hd n).trans
  exact (Real.le_exp_log _).trans (exp_le_exp.mpr (by linarith [large_gap hl hu]))

/-- One witness size, after counting all choices of the destination set. -/
theorem counted {q v : ℕ} (hq : 70 ≤ q) (hv : 1 ≤ v)
    (hp : (v:ℝ) = 2*p*q) :
    ((2*q).choose v:ℝ) * exp (-(q:ℝ)*(charge p + loss p)) ≤
    exp (-1.68 - 0.4*v) := by
  have hq' : (70:ℝ) ≤ q := by exact_mod_cast hq
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hvp : (0:ℝ) < v := by linarith
  have hpp : 0 < p := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) q)]
  have he : exp 1 * ((2*q:ℕ):ℝ) / v = exp (1-log p) := by
    rw [exp_sub,exp_log hpp]
    push_cast
    field_simp
    rw [hp]; ring
  have hc := Chvatal.choose_le_exp_pow (2*q) hv
  rw [he,← exp_nat_mul] at hc
  have hl : 1.68 + 0.4*v ≤ (q:ℝ)*loss p := by
    unfold loss
    split <;> linarith
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add]
  apply exp_le_exp.mpr
  unfold charge
  linarith [congrArg (fun x => x*(1-log p)) hp]

end
end AKS701.Rate
