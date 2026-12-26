import AKS701.LawRates
import AKS701.CertDefs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! At scale 2^104, a uniform error would overwhelm the tiny
minority densities. Keep the factor x in the atanh remainder so the
logarithm enclosure shrinks near 1. -/
namespace AKS701.Law.Cert
open Real Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

noncomputable section
def v (i : ℕ) := (i:ℝ)/Q
variable {i a b : ℕ}
theorem qp : 0 < (Q:ℝ) := by norm_num [Q]
theorem qn : 0 < Q := by decide
theorem v_nn (i : ℕ) : 0 ≤ v i := div_nonneg (Nat.cast_nonneg i) qp.le
theorem v_mono (h : a ≤ b) : v a ≤ v b := div_le_div_of_nonneg_right (by exact_mod_cast h) qp.le
theorem v_one : v Q = 1 := div_self qp.ne'
theorem v_sub (h : a ≤ b) : v (b-a) = v b - v a := by rw [v,v,v,Nat.cast_sub h,sub_div]
theorem v_flip (h : i ≤ Q) : v (Q-i) = 1-v i := by rw [v_sub h,v_one]
theorem v_add (a b : ℕ) : v (a+b) = v a+v b := by rw [v,v,v,Nat.cast_add,add_div]
theorem v_val (i : ℕ) : (i:ℝ) = v i * Q := (div_mul_cancel₀ (i:ℝ) qp.ne').symm
theorem v_L : v L ≤ log 2 := by norm_num [v,Q,L]; linarith [log_two_gt_d9]
theorem v_U : log 2 ≤ v U := by norm_num [v,Q,U]; linarith [log_two_lt_d9]

def partialLog (x : ℝ) := 2 * ∑ j ∈ range 8, x^(2*j+1) / (2*j+1)

theorem expand (hb : 0 < (b:ℝ)) :
    (↑(num a b):ℝ) / den b = Q*partialLog ((a:ℝ)/b) := by
  unfold num den partialLog
  norm_num [sum_range_succ]
  field_simp
  ring

theorem floor_series (hb : 0 < (b:ℝ)) :
    (series a b:ℝ) ≤ Q*partialLog ((a:ℝ)/b) ∧
      Q*partialLog ((a:ℝ)/b) ≤ (series a b:ℝ)+1 := by
  have hn : 0 < b := by exact_mod_cast hb
  have hd : 0 < den b := by unfold den; positivity
  have hr : 0 < (den b:ℝ) := by exact_mod_cast hd
  rw [← expand hb,le_div_iff₀ hr,div_le_iff₀ hr]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (num a b) (den b)
  · have h := Nat.div_add_mod (num a b) (den b)
    have h' := Nat.mod_lt (num a b) hd
    have h'' : num a b ≤ (series a b + 1) * den b := by
      unfold series; rw [add_mul,one_mul,mul_comm]; omega
    exact_mod_cast h''

theorem small_series {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/3) :
    Q*partialLog x ≤ Q*log ((1+x)/(1-x)) ∧
    Q*log ((1+x)/(1-x)) ≤ Q*partialLog x+Q*x/10000000 := by
  have h1 : x < 1 := by linarith
  have h₂ : 8/9 ≤ 1-x^2 := by nlinarith
  have h₃ : x^16/(1-x^2) ≤ 1/20000000 :=
    (div_le_div₀ (by norm_num : (0:ℝ) ≤ (1/3:ℝ)^16)
      (pow_le_pow_left₀ hx hx' 16) (by norm_num : (0:ℝ) < 8/9) h₂).trans (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg qp.le hx)
  have h₅ := log_div_le_sum_range_add hx h1 8
  change (1:ℝ)/2 * log _ ≤ _ + x^17/(1-x^2) at h₅
  unfold partialLog
  constructor
  · exact mul_le_mul_of_nonneg_left (by linarith [sum_range_le_log_div hx h1 8]) qp.le
  · rw [show x^17/(1-x^2) = x*(x^16/(1-x^2)) by ring] at h₅
    linarith only [h₄,mul_le_mul_of_nonneg_left h₅ qp.le]

theorem good_pos (hg : good i = true) : 0 < v i := by
  simp only [good, Bool.and_eq_true,decide_eq_true_eq] at hg
  apply div_pos _ qp
  have h : i ≠ 0 := by
    rintro rfl; norm_num [Q,red] at hg
  exact_mod_cast Nat.pos_of_ne_zero h

theorem reduce (hg : good i = true) :
    (remLog i:ℝ) ≤ Q * (-(log (v i)) - shift i * log 2) ∧
    Q * (-(log (v i)) - shift i * log 2) ≤ (remLog i:ℝ)+pad i := by
  have hv := good_pos hg
  simp only [good, Bool.and_eq_true,decide_eq_true_eq] at hg
  have hr : (red i:ℝ) ≤ Q := by exact_mod_cast hg.2
  have hr' : (Q:ℝ) ≤ 2*red i := by exact_mod_cast hg.1
  have hq := qp
  have hp : 0 < (red i:ℝ) := by linarith
  let x := (↑(Q-red i:ℕ):ℝ) / ↑(Q+red i:ℕ)
  have hb : 0 < (↑(Q+red i:ℕ):ℝ) := by push_cast; positivity
  have hx : 0 ≤ x := div_nonneg (by positivity) hb.le
  have hx' : x ≤ 1/3 := by
    dsimp only [x]; rw [div_le_iff₀ hb,Nat.cast_sub hg.2,Nat.cast_add]; linarith
  have he : (1+x)/(1-x) = (Q:ℝ)/red i := by
    rw [div_eq_div_iff (by linarith : 1-x ≠ 0) hp.ne']
    dsimp only [x]; rw [Nat.cast_sub hg.2,Nat.cast_add]
    field_simp; ring
  have he' : (red i:ℝ)/Q = (2:ℝ)^shift i*v i := by unfold v red; push_cast; ring
  have hw : log ((1+x)/(1-x)) = -(log (v i)) - shift i * log 2 := by
    rw [he,← inv_div,log_inv,he',log_mul (by positivity) hv.ne',log_pow]; ring
  have hf := floor_series (a := Q-red i) hb
  have hu := small_series hx hx'
  have hrx : Q*x ≤ (↑(Q-red i:ℕ):ℝ) := by
    dsimp only [x]
    rw [← mul_div_assoc,div_le_iff₀ hb,mul_comm (Q:ℝ)]
    exact mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
  have hpad : (↑(Q-red i:ℕ):ℝ)/10000000 + 1 ≤ pad i := by
    have hm : Q-red i ≤ ((Q-red i)/10000000+1)*10000000 := by omega
    have hm' : (↑(Q-red i:ℕ):ℝ) ≤ ((↑((Q-red i)/10000000:ℕ):ℝ)+1)*10000000 :=
      by exact_mod_cast hm
    unfold pad; rw [Nat.cast_add,Nat.cast_ofNat]; linarith
  rw [hw] at hu
  change (remLog i:ℝ) ≤ Q*partialLog x ∧ Q*partialLog x ≤ (remLog i:ℝ)+1 at hf
  exact ⟨hf.1.trans hu.1,hu.2.trans (by linarith only [hf.2,hrx,hpad])⟩

theorem log_bounds (hg : good i = true) : v (lo i) ≤ -log (v i) ∧ -log (v i) ≤ v (hi i) := by
  obtain ⟨hl,hu⟩ := reduce hg
  have h₁ := (div_le_iff₀ qp).mp v_L
  have h₂ := (le_div_iff₀ qp).mp v_U
  have hp := Nat.cast_nonneg (α := ℝ) (shift i)
  unfold v at hl hu
  unfold lo hi v
  rw [div_le_iff₀ qp,le_div_iff₀ qp]
  push_cast
  constructor
  · linarith only [hl,mul_le_mul_of_nonneg_left h₁ hp]
  · linarith only [hu,mul_le_mul_of_nonneg_left h₂ hp]
end
end AKS701.Law.Cert
