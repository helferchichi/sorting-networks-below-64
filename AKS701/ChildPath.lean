import AKS701.ChildRate

/-!
# A path obstruction for general compression potentials

This is not a network depth lower bound. We keep the noiseless
compression interface and the same short-packet target at every real
density. Neither a particular potential formula, regular variation,
nor any differentiability is assumed. An extreme split forces a
lower bound on the charged fast height before any clock is chosen.
-/
namespace AKS701.Charged.Path
open Law Real
open AKS701.Grouped (a b cost comp_price ord_price)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {V : ℝ → ℝ → ℝ} {θ φ p : ℝ} {h f u w : ℕ}

/-- Only the zero-noise part of the induction is assumed. The two
child entropy caps are permitted, unlike the older scalar test. -/
structure Admissible (V : ℝ → ℝ → ℝ) (θ : ℝ) : Prop where
  seed : ∀ {p : ℝ}, valid p → rare p ≤ 8*V p 0
  top : ∀ {p c : ℝ}, valid p → 0 ≤ c → c ≤ H p → V p c ≤ V p (H p)
  split : ∀ {p d u v C : ℝ}, Split p d → 0 ≤ u → 0 ≤ v →
    C = I p d+(u+v)/2 → C+d*log 2 ≤ H p →
    u ≤ H (p-d) → v ≤ H (p+d) →
    V (p-d) u + V (p+d) v ≤ 2*(θ*V p C)

/-- The packet interface from Weave.fast_cost, before any envelope,
Young inequality, or decomposition of the potential. -/
def Short (V : ℝ → ℝ → ℝ) (θ : ℝ) (h f : ℕ) : Prop :=
  ∀ {p M c : ℝ}, valid p → 0 ≤ M → 0 ≤ c → M ≤ 2*dy (8*h)*c →
    M*rare p ≤ (dy (8*h))^2*c/16 →
    M*(8*θ^f*V p (H p)) ≤ (dy (8*h))^3/4096*c

theorem actual : Admissible Child.best θ₀ := by
  refine ⟨fun hp => Child.best_lo hp,?_,?_⟩
  · intro p c hp hc hh
    simpa using Child.best_noise hp (η := 0) (by norm_num) hc (by simpa using hh)
  · intro p d u v C hs hu hv hc hb hl hr
    simpa using Child.contract_three Law.Cert.compression_test (η := 0)
      (by norm_num) hs hu hv hc (by simpa using hb) (by simpa using hl) (by simpa using hr)

theorem actual_short (Q : Weave.Param) : Short Child.best θ₀ Q.h Q.fast := by
  intro p M c hp hm hc hv hs
  have he : Q.r0 = dy (8*Q.h) := by
    unfold Weave.Param.r0 Weave.Param.z; rw [← mul_assoc]; rfl
  have ha := Weave.fast_cost (Z := Q) hp hm hc (by rwa [he]) (by rwa [he])
  rwa [Weave.Param.thin,he] at ha

/-- A split in which every 1 goes to the upper child saturates the
parent's orientation-adjusted entropy budget. -/
theorem endpoint (hp : 0 < p) :
    I p p+(0+H (p+p))/2+p*log 2 = H p := by
  have hh : Law.h (p+p) = 2*Law.h p-2*p*log 2 := by
    unfold Law.h
    rw [← two_mul p,log_mul (by norm_num) hp.ne']
    ring
  have h₀ : Law.h 0 = 0 := by simp [Law.h]
  rw [I,J,sub_self,h₀,show H (p+p) = Law.h (p+p)+Law.h (1-(p+p)) from rfl,hh]
  ring

theorem step (ad : Admissible V θ) (ht : 0 ≤ θ) (hp : 0 < p) (hu : p ≤ 1/2) :
    V (p+p) (H (p+p)) ≤ 2*θ*V p (H p) := by
  have hs : Split p p := ⟨hp.le,le_rfl,by linarith⟩
  have hh : 0 ≤ H (p+p) := hs.high.rare_nn.trans (hs.high.rare_X.trans hs.high.H_lower)
  have hl : 0 ≤ H (p-p) := hs.low.rare_nn.trans (hs.low.rare_X.trans hs.low.H_lower)
  let C := I p p+(0+H (p+p))/2
  have he : C+p*log 2 = H p := endpoint hp
  have hc : 0 ≤ C := by unfold C; linarith only [hs.I_nn,hh]
  have hmax : C ≤ H p := by linarith only [he,mul_nonneg hp.le (log_nonneg (by norm_num : (1:ℝ)≤2))]
  have h₀ := ad.seed hs.low
  have h₁ := ad.split hs le_rfl hh (C := C) rfl he.le hl le_rfl
  have h₂ := mul_le_mul_of_nonneg_left (ad.top hs.valid hc hmax) ht
  linarith only [h₀,h₁,h₂,hs.low.rare_nn]

/-- Follow the upper child k times, ending at density 1/2. -/
theorem path (ad : Admissible V θ) (ht : 0 ≤ θ) (k : ℕ) :
    1/16 ≤ (2*θ)^k * V (dy (k+1)) (H (dy (k+1))) := by
  induction k with
  | zero =>
    have hp : valid (dy (0+1)) := by norm_num [valid,dy]
    have hh := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
    have hv : rare (dy (0+1)) = 1/2 := by norm_num [rare,dy]
    rw [pow_zero,one_mul]
    linarith only [ad.top hp le_rfl hh,ad.seed hp,hv]
  | succ k ih =>
    have hu : dy (k+1+1) ≤ 1/2 :=
      (dy_anti (by omega : 1 ≤ k+1+1)).trans (by norm_num [dy])
    have he : dy (k+1+1)+dy (k+1+1) = dy (k+1) := by
      rw [dy_add (k+1) 1]; norm_num [dy]; ring
    have hp := step ad ht (dy_pos (k+1+1)) hu
    rw [he] at hp
    rw [pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hp (by positivity))

/-- At the extreme feasible packet, M = 2δ and p = δ/32,
both packet constraints are tight. No limiting argument is used. -/
theorem forced_decay (ad : Admissible V θ) (ht : 0 ≤ θ) (pay : Short V θ h f) :
    θ^f ≤ θ^(8*h+4)*dy (8*h+8) := by
  let D := dy (8*h)
  let k := 8*h+4
  have hD : 0 < D := dy_pos _
  have hD' : D ≤ 1 := (dy_anti (Nat.zero_le (8*h))).trans (by simp [dy])
  have he : dy (k+1) = D/32 := by
    rw [show k+1 = 8*h+5 by unfold k; omega,dy_add]
    change D*dy 5 = _
    norm_num [dy]; ring
  have hp : valid (dy (k+1)) := by rw [he]; constructor <;> linarith
  have hr : rare (dy (k+1)) = D/32 := by rw [he,rare,min_eq_left (by linarith)]
  have hpay := pay (M := 2*D) (c := 1) hp (by positivity) (by norm_num)
    (by rw [mul_one]) (by
      rw [hr]; change 2*D*(D/32) ≤ D^2*1/16; apply le_of_eq; ring)
  rw [mul_one] at hpay
  have hpath := path ad ht k
  have ha : θ^f ≤ (2*θ)^k*D^2/4096 := by
    apply le_of_mul_le_mul_left _ hD
    have hm := mul_le_mul_of_nonneg_left hpath (show 0 ≤ 16*D*θ^f by positivity)
    have hb := mul_le_mul_of_nonneg_left hpay (show 0 ≤ (2*θ)^k by positivity)
    change (2*θ)^k*(2*D*(8*θ^f*V (dy (k+1)) (H (dy (k+1))))) ≤ (2*θ)^k*(D^3/4096) at hb
    linarith only [hm,hb]
  refine ha.trans_eq ?_
  unfold k D
  rw [mul_pow (2:ℝ) θ,dy,dy,pow_add (2:ℝ) _ 4,pow_add (2:ℝ) _ 8]
  field_simp
  ring

private theorem price_of_decay {r : ℝ} (hp : 0 < r) (hu : r < 1) (j k m : ℕ)
    (hd : r^j ≤ r^k*dy m) : (k:ℝ)+cost r*m ≤ j := by
  have ht : 0 < -log r := neg_pos.mpr (log_neg hp hu)
  have he := log_le_log (by positivity) hd
  rw [log_pow,log_mul (by positivity) (dy_pos m).ne',log_pow,
    dy,log_div one_ne_zero (by positivity),log_one,log_pow] at he
  rw [← le_sub_iff_add_le',cost,div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [he]

theorem short_floor (ad : Admissible V θ) (ht : 0 < θ) (hu : θ < 1)
    (pay : Short V θ h f) :
    8*(h:ℝ)+4+cost θ*(8*h+8) ≤ f := by
  have h₁ := price_of_decay ht hu _ _ _ (forced_decay ad ht.le pay)
  push_cast at h₁
  exact h₁

def floorPrice (θ φ : ℝ) := 4*cost θ+2+6*cost φ

/-- Conditional lower bound for the charged price. The full compression
and ordering targets, radix, and layer multiplicities have been fixed.
The actual network depth is not lower bounded here. -/
theorem price_floor (ad : Admissible V θ) (ht : 0 < θ) (hu : θ < 1)
    (hp : 0 < φ) (hq : φ < 1) (hh : 1 ≤ h) (pay : Short V θ h f)
    (full : θ^u ≤ dy (16*h+20)) (order : φ^w ≤ dy (16*h+18)) :
    floorPrice θ φ < (2*(f:ℝ)+u+3*w)/(8*h-4) := by
  have h₁ := short_floor ad ht hu pay
  have h₂ := price_of_decay ht hu u 0 (16*h+20) (by simpa using full)
  have h₃ := price_of_decay hp hq w 0 (16*h+18) (by simpa using order)
  have ha : 0 < cost θ := div_pos (log_pos (by norm_num)) (neg_pos.mpr (log_neg ht hu))
  have hb : 0 < cost φ := div_pos (log_pos (by norm_num)) (neg_pos.mpr (log_neg hp hq))
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  push_cast at h₂ h₃
  rw [floorPrice,lt_div_iff₀ (by linarith : (0:ℝ) < 8*h-4)]
  linarith only [h₁,h₂,h₃,ha,hb]

theorem actual_floor (Q : Weave.Param) :
    floorPrice θ₀ φ₀ < (2*(Q.fast:ℝ)+Q.full+3*Q.polar)/(8*Q.h-4) :=
  price_floor actual (by norm_num [θ₀]) (by norm_num [θ₀])
    (by norm_num [φ₀]) (by norm_num [φ₀]) (by have := Q.base; omega)
    (actual_short Q) Q.card.full_ok Q.card.order_ok

theorem gap :
    649685422040031/10000000000000 < floorPrice θ₀ φ₀ ∧
    floorPrice θ₀ φ₀ < 649685422040032/10000000000000 ∧
    66701872126/10000000000000 < coefficient-floorPrice θ₀ φ₀ ∧
    coefficient-floorPrice θ₀ φ₀ < 66701872128/10000000000000 := by
  change 649685422040031/10000000000000 < 4*a+2+6*b ∧
    4*a+2+6*b < 649685422040032/10000000000000 ∧
    66701872126/10000000000000 < coefficient-(4*a+2+6*b) ∧
    coefficient-(4*a+2+6*b) < 66701872128/10000000000000
  unfold coefficient
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [comp_price.1,comp_price.2,ord_price.1,ord_price.2]

end
end AKS701.Charged.Path
