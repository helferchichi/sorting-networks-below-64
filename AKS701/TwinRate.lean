import AKS701.Rate

/-!
# Rates for two independent incoming matrices

The number of source columns is now 2q, not q. The two walks share
one bound on the total number of marked keys. At most four exceptional
keys per destination will be charged separately in the physical circuit.
-/
namespace AKS701.TwinRate
open Real Walk
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096

theorem boundU : exp (0.25) ≤ 1.28402542 := by
  apply ExpBounds.exp_le' (0.25) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.25) / 2^3)]; norm_num

theorem boundA : 1.0082022 ≤ exp (0.25*0.032675) := by
  apply ExpBounds.le_exp' (0.25*0.032675) 0 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.25*0.032675) / 2^0)]; norm_num

theorem boundB : 1.0062695 ≤ exp (0.25*0.025) := by
  apply ExpBounds.le_exp' (0.25*0.025) 0 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.25*0.025) / 2^0)]; norm_num

theorem boundK : 1.6 ≤ exp (0.471) := by
  apply ExpBounds.le_exp' (0.471) 2 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (0.471) / 2^2)]; norm_num

theorem boundSmall : exp (1.18) ≤ 3.3 := by
  apply ExpBounds.exp_le' (1.18) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1.18) / 2^3)]; norm_num

theorem boundFour : 4 ≤ exp (1.39) := by
  apply ExpBounds.le_exp' (1.39) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (1.39) / 2^3)]; norm_num

theorem boundEleven : 11 ≤ exp (2.45) := by
  apply ExpBounds.le_exp' (2.45) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2.45) / 2^4)]; norm_num

theorem boundRootHi : exp (2^25*0.0009^2/16) ≤ 5.5 := by
  apply ExpBounds.exp_le' (2^25*0.0009^2/16) 3 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (2^25*0.0009^2/16) / 2^3)]; norm_num

theorem boundRootLo : 41 ≤ exp (4200*0.0009-0.01) := by
  apply ExpBounds.le_exp' (4200*0.0009-0.01) 4 (by rw [abs_le]; constructor <;> norm_num)
  all_goals rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ (4200*0.0009-0.01) / 2^4)]; norm_num

def drift (p : ℝ) := 0.0045 + 1.127*p
def charge := Rate.charge
def loss (p : ℝ) := if p ≤ 0.002 then 65*p else 0.8*p+0.048
def tilt (p : ℝ) := log (0.0066/p)/2
def big (p : ℝ) := 928*p - 658*(drift p-0.0066)

variable {p : ℝ}

theorem drift_bounds (hl : 0.002 ≤ p) (hu : p ≤ 0.75) :
    0.0066 ≤ drift p ∧ p < drift p ∧ drift p ≤ 1 := by
  unfold drift
  exact ⟨by linarith,by linarith,by linarith⟩

theorem denom (hp : 0 ≤ p) :
    0.001098 ≤ delta 0.25 (drift p) p := by
  have hA := tangent (0.25*drift p) (0.25*0.032675)
  have hpos : 0 ≤ 1 + (0.25*drift p - 0.25*0.032675) := by unfold drift; linarith
  have h := (mul_le_mul_of_nonneg_right boundA hpos).trans hA
  unfold delta
  unfold drift at *
  linarith [mul_le_mul_of_nonneg_left boundU hp]

def majorant (p : ℝ) := p*0.28402542 + 1 - 1.0062695*(1 + (0.25*p-0.25*0.025))

theorem ratio_upper (hp : 0 ≤ p) :
    ratio 0.25 (drift p) p ≤ 1 + majorant p / 0.001098 := by
  have hd := denom hp
  have hpos : 0 < delta 0.25 (drift p) p := by linarith
  have hB := tangent (0.25*p) (0.25*0.025)
  have h := (mul_le_mul_of_nonneg_right boundB
    (by linarith : 0 ≤ 1 + (0.25*p-0.25*0.025))).trans hB
  have hn : 0 ≤ majorant p := by unfold majorant; linarith
  have hm : exp (0.25*drift p)-exp (0.25*p) ≤ delta 0.25 (drift p) p + majorant p := by
    unfold delta majorant
    linarith [mul_le_mul_of_nonneg_left boundU hp]
  unfold ratio
  apply (div_le_div_of_nonneg_right hm hpos.le).trans
  rw [add_div,div_self hpos.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hn (by norm_num) hd)

theorem large_gap (hl : 0.002 ≤ p) (hu : p ≤ 0.75) :
    charge p + 2*log (ratio 0.25 (drift p) p) + (0.8*p + 0.048) ≤ 0.25 * big p := by
  have hp : 0 < p := by linarith
  have hd : 0 < delta 0.25 (drift p) p := by linarith [denom hp.le]
  have hx : 0 < ratio 0.25 (drift p) p := by
    apply div_pos _ hd
    exact sub_pos.mpr (exp_lt_exp.mpr (by linarith [(drift_bounds hl hu).2.1]))
  have ht := Rate.log_tangent hx (by norm_num : (0:ℝ) < 1.6)
  have hk : log 1.6 ≤ 0.471 := (log_le_iff_le_exp (by norm_num)).mpr boundK
  have hm := ratio_upper hp.le
  have div1 (x : ℝ) : x/1.6 = (5/8)*x := by rw [div_eq_mul_inv,mul_comm x]; norm_num
  have div2 (x : ℝ) : x/0.001098 = (1000000/1098)*x := by rw [div_eq_mul_inv,mul_comm x]; norm_num
  rw [div1] at ht
  rw [div2] at hm
  unfold majorant at hm
  unfold big charge
  unfold drift at ht hm ⊢
  linarith only [hp,ht,hk,hm,Rate.charge_upper hp]

theorem div_eps (x : ℝ) : x/0.0066 = (10000/66)*x := by
  rw [div_eq_mul_inv, mul_comm x]; norm_num

theorem tilt_lower (hp : 0 < p) (hu : p ≤ 0.002) :
    1.18 ≤ 2 * tilt p := by
  unfold tilt
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply (le_log_iff_exp_le (by positivity)).mpr
  apply boundSmall.trans
  rw [le_div_iff₀ hp]; linarith

theorem tilt_exp (hp : 0 < p) : exp (2*tilt p) = 0.0066/p := by
  unfold tilt
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), exp_log (by positivity)]

theorem cramer (hp : 0 < p) :
    1-p + p*exp (2*tilt p) ≤ exp (2*tilt p*0.0066) := by
  have h := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 0.0066))
  have he : log (p/0.0066) = -(2*tilt p) := by
    unfold tilt
    rw [log_div hp.ne' (by norm_num), log_div (by norm_num) hp.ne']
    ring
  rw [he,div_eps] at h
  rw [tilt_exp hp,mul_div_cancel₀ _ hp.ne']
  linarith [add_one_le_exp (2*tilt p*0.0066)]

theorem small_gap (hp : 0 < p) (hu : p ≤ 0.002) :
    charge p + 2*(p/0.0066)^2 + 65*p ≤ tilt p * (320*p) := by
  have hw := tilt_lower hp hu
  have he : -6 ≤ log (0.0066:ℝ) := by
    have h : log ((0.0066:ℝ)⁻¹) ≤ 6 :=
      (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) Numeric.lowerInv)
    rw [log_inv] at h
    linarith
  have he' : log p = log 0.0066 - 2*tilt p := by
    unfold tilt
    rw [log_div (by norm_num) hp.ne']
    ring
  unfold charge Rate.charge
  rw [he', div_eps]
  nlinarith [mul_le_mul_of_nonneg_left he hp.le, mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_left hu hp.le]

theorem small_mgf (hp : 0 < p) (hu : p ≤ 0.002) (n : ℕ) :
    E p 0.0066 n (excess (tilt p) (304*0.0066)) ≤ exp ((p/0.0066)^2) := by
  have ht : 0 ≤ tilt p := by linarith [tilt_lower hp hu]
  apply (small ⟨hp.le,by linarith⟩ ht (cramer hp) _ _).trans
  have h : exp (-(2*tilt p*(304*0.0066))) ≤ (p/0.0066)^2 := by
    calc
      _ ≤ exp (-(2*tilt p) + -(2*tilt p)) := exp_le_exp.mpr (by linarith)
      _ = _ := by rw [exp_add,exp_neg,tilt_exp hp,inv_div, sq]
  linarith [add_one_le_exp ((p/0.0066)^2)]

theorem large_mgf (hl : 0.002 ≤ p) (hu : p ≤ 0.75) (n : ℕ) :
    E p (drift p) n (fun x => exp (0.25*x)) ≤
      exp ((0.25*big p - charge p - (0.8*p+0.048))/2) := by
  have hp : Prob p := ⟨by linarith,by linarith⟩
  have hd : 0 < delta 0.25 (drift p) p := by linarith [denom hp.1]
  apply (large hp (by norm_num) (drift_bounds hl hu).2.1.le hd n).trans
  exact (Real.le_exp_log _).trans (exp_le_exp.mpr (by linarith [large_gap hl hu]))

theorem counted {q v : ℕ} (hq : 35 ≤ q) (hv : 1 ≤ v)
    (hp : (v:ℝ) = 2*p*q) :
    ((2*q).choose v:ℝ) * exp (-(q:ℝ)*(charge p + loss p)) ≤
    exp (-1.68 - 0.4*v) := by
  have hq' : (35:ℝ) ≤ q := by exact_mod_cast hq
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hvp : (0:ℝ) < v := by linarith
  have hpp : (0:ℝ) < p := by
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
  unfold charge Rate.charge
  linarith [congrArg (fun x => x*(1-log p)) hp]

end
end AKS701.TwinRate
