import AKS701.Pulse.Rates

/-!
The concentration tolerance is absolute: thin times the capacity, not
thin times the actual number of wires. Thus even a very short nonempty
arrival can use the floor quotient, with no padding by artificial bits.
-/
namespace AKS701.Pulse
open Real Law
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {a l m w : ℕ}

def room (Z : Param) (l : ℕ) := (2:ℝ)^l * Z.thin^2 / 16
theorem room_nn (Z : Param) (l : ℕ) : 0 ≤ room Z l := by unfold room; positivity

theorem log_vol {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 2*(2:ℝ)^l) :
    log (v+1) ≤ (l:ℝ)+2 := by
  have hp : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  apply (log_le_log (by linarith : 0 < v+1) (show v+1 ≤ 2^(l+2) by
    rw [pow_add]; linarith)).trans
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat]
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (l:ℝ)+2)

theorem intake_price (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) :
    200000*((l:ℝ)+2)*2^a ≤ (2:ℝ)^l*Z.thin^2 := by
  induction l,hl using Nat.le_induction with
  | base =>
    have hb : 200000*(a+Z.block+2) ≤ (2:ℕ)^(36+Z.h/64) := by
      rw [pow_add,show (2:ℕ)^36=68719476736 by decide]
      have ht : Z.h/64 < 2^(Z.h/64) := Nat.lt_two_pow_self
      have hp := Z.sizes.2.2.2.2.2
      have := Z.limits
      omega
    have hb' : 200000*((↑(a+Z.block:ℕ):ℝ)+2) ≤ (2:ℝ)^(36+Z.h/64) := by exact_mod_cast hb
    apply (mul_le_mul_of_nonneg_right hb' (by positivity : (0:ℝ) ≤ 2^a)).trans
    rw [Z.thin_dy,dy,← mul_div_assoc,le_div_iff₀ (by positivity),mul_one,
      ← pow_add,← pow_add,show 36+Z.h/64+a+(12*Z.z+24) = a+Z.block by unfold Param.block; omega]
  | succ l h ih =>
    rw [Nat.cast_succ,pow_succ (2:ℝ) l]
    linarith [mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) (show (0:ℝ) ≤ 2^a by positivity)]

theorem log_room (hl : Z.block ≤ l) {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 2*(2:ℝ)^l) :
    log (v+1) ≤ room Z l := by
  have hh := intake_price (a := 0) (Nat.zero_le _) (by simpa using hl : 0+Z.block ≤ l)
  rw [pow_zero,mul_one] at hh
  unfold room
  linarith [log_vol hv h,Nat.cast_nonneg (α := ℝ) l]

theorem entropy_room (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) :
    ((2:ℝ)^(2*2^a:ℕ)) ≤ exp (room Z l) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]; push_cast
  have hx : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := intake_price ha hl
  unfold room
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ 2^a),
    show 0 ≤ (l:ℝ)*2^a by positivity,show (0:ℝ) ≤ 2^a by positivity]

theorem block_room (hl : Z.block ≤ l) :
    ((2:ℝ)^Z.block+1)^(2*2^(l+1-Z.block):ℕ) ≤ exp (room Z l) := by
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]; push_cast
  have hp := log_vol (l := Z.block) (by positivity : (0:ℝ) ≤ 2^Z.block)
    (by linarith [show (0:ℝ) ≤ 2^Z.block by positivity])
  have hh := intake_price (Z := Z) (a := 0) (Nat.zero_le _) (by simp)
    (l := Z.block)
  rw [pow_zero,mul_one] at hh
  have h₀ : 64*log (2^Z.block+1) ≤ (2:ℝ)^Z.block*Z.thin^2 := by
    linarith [Nat.cast_nonneg (α := ℝ) Z.block]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^(l+1-Z.block))
  rw [← mul_assoc _ ((2:ℝ)^Z.block),← pow_add,Nat.sub_add_cancel (by omega : Z.block ≤ l+1),
    pow_succ] at h₁
  unfold room
  linarith

theorem noise_room (ha : a ≤ Z.full) (hl : a+Z.block ≤ l) (hw : 0 < w)
    (h : (2:ℝ)^a*w ≤ 2*2^l) :
    ∃ η : ℝ, 0 ≤ η ∧ 5*log ((2:ℝ)^a*w+1) ≤ w*η ∧
      (2:ℝ)^a*w*(136*√η) ≤ Z.thin*2^l := by
  let M := (2:ℝ)^a*w
  let η := 5*log (M+1)/(w:ℝ)
  have hw' : (0:ℝ) < w := by exact_mod_cast hw
  have hm : 0 < M := by unfold M; positivity
  have he : 0 ≤ η := div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith))) hw'.le
  have hr : M*η = 5*log (M+1)*2^a := by unfold η M; field_simp
  refine ⟨η,he,?_,?_⟩
  · change 5*log (M+1) ≤ _
    unfold η
    exact le_of_eq (mul_div_cancel₀ _ hw'.ne').symm
  change M*(136*√η) ≤ _
  apply le_of_sq_le_sq _ (mul_nonneg Z.thin_pos.le (by positivity))
  rw [mul_pow,mul_pow 136,sq_sqrt he,mul_pow Z.thin]
  have hx : 2*136^2*(M*η) ≤ (2:ℝ)^l*Z.thin^2 := by
    rw [hr]
    apply le_trans _ (intake_price ha hl)
    linarith [mul_le_mul_of_nonneg_right (log_vol hm.le h) (show (0:ℝ) ≤ 2^a by positivity),
      show 0 ≤ ((l:ℝ)+2)*2^a by positivity]
  have ht := mul_le_mul_of_nonneg_right (show M ≤ 2*2^l from h)
    (show 0 ≤ 136^2*(M*η) by positivity)
  linarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2^l by positivity)]

theorem centers_room {v k j : ℝ} (hl : Z.block ≤ l) (hv : 0 < v)
    (h : v ≤ 2*2^l) (_hk : 0 ≤ k) (hk' : k ≤ exp (room Z l))
    (hj : 0 ≤ j) (hj' : j ≤ exp (room Z l)) :
    k*j*(v+1) ≤ exp (v*(Z.thin*2^l/v)^2/2) := by
  have hm := (log_le_iff_le_exp (by positivity : 0 < v+1)).mp (log_room hl hv.le h)
  apply (mul_le_mul (mul_le_mul hk' hj' hj (exp_pos _).le) hm (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  have ht := Z.thin_pos
  unfold room
  field_simp
  nlinarith [show (0:ℝ) ≤ 2^l by positivity]

end
end AKS701.Pulse
