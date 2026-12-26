import AKS701.ChildPath

/-!
# A branching obstruction for the compression interface

This statement is about the charge of the short-packet estimate, not
a lower bound on sorting. The potential may be arbitrary, with no
continuity, asymptotics or monotonicity apart from the comparisons
to the entropy cap in Path.Admissible. The proof chooses a feasible
cost recursively; it never assumes the potential increases with cost.

Retain a small positive low child and pass an auxiliary resource to
both children. Their total power grows fast enough to force a stronger
lower bound than following a single path.
-/
namespace AKS701.Refined.Branch
open Law Real Filter
open scoped Topology
open AKS701.Charged.Path (Admissible Short)
open AKS701.Grouped (a b cost comp_iff ord_iff comp_price ord_price)
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 6000
variable {V : ℝ → ℝ → ℝ} {p d m : ℝ} {h f u w : ℕ}

def ρ : ℝ := 1/586
def σ : ℝ := 585/293
def γ : ℝ := 4485/4973
def ξ : ℝ := 9/10
def Q : ℝ := 999/1000

private theorem rho_pos : 0 < ρ := by norm_num [ρ]
private theorem sigma_pos : 0 < σ := by norm_num [σ]
private theorem q_nn : 0 ≤ Q := by norm_num [Q]

/-- All comparisons of fractional powers here are integer checks.
The two lower supports leave a positive margin of 2/10^9. -/
theorem powers : 2*θ₀ ≤ ρ^γ+σ^γ ∧ ρ^ξ+σ^ξ ≤ 2*θ₀*Q := by
  have h₁ : 3189450/1000000000 ≤ ρ^γ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4973:ℕ) ≠ 0) (rpow_nonneg rho_pos.le _)
    rw [← rpow_mul_natCast rho_pos.le,show γ*↑(4973:ℕ) = ↑(4485:ℕ) by norm_num [γ],
      rpow_natCast,ρ,div_pow,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have h₂ : 1865610552/1000000000 ≤ σ^γ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4973:ℕ) ≠ 0) (rpow_nonneg sigma_pos.le _)
    rw [← rpow_mul_natCast sigma_pos.le,show γ*↑(4973:ℕ) = ↑(4485:ℕ) by norm_num [γ],
      rpow_natCast,σ,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have h₃ : ρ^ξ ≤ 323/100000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast rho_pos.le,show ξ*↑(10:ℕ) = ↑(9:ℕ) by norm_num [ξ],
      rpow_natCast,ρ]
    norm_num
  have h₄ : σ^ξ ≤ 186321/100000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast sigma_pos.le,show ξ*↑(10:ℕ) = ↑(9:ℕ) by norm_num [ξ],
      rpow_natCast,σ]
    norm_num
  unfold θ₀ Q
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- The resource m is at most the density. This cap is deliberately
smaller than H(p), so the orientation charge also fits. -/
def cap (p m : ℝ) := -m*log p+p/4-4*p^2

private theorem edge (hp : 0 < p) (hu : p ≤ 1/16) (hm : 0 < m) (hl : m ≤ p) :
    0 ≤ cap p m ∧ cap p m+p*log 2 ≤ H p := by
  have hlp := log_nonpos hp.le (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_nonneg hm.le (neg_nonneg.mpr hlp)
  have h₃ := mul_le_mul_of_nonneg_right hl (neg_nonneg.mpr hlp)
  have ha : 0 < 1-p := by linarith
  have h₄ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos ha) ha.le
  have h₅ := mul_le_mul_of_nonneg_left log_two_lt_d9.le hp.le
  unfold cap H Law.h
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hp,sq_nonneg p]

private theorem cap_le (hp : 0 < p) (hu : p ≤ 1/16) (hm : 0 < m) (hl : m ≤ p) :
    cap p m ≤ H p := by
  have h₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  exact (le_add_of_nonneg_right (mul_nonneg hp.le h₂)).trans (edge hp hu hm hl).2

/-- At d = p - ρ m the low child has density ρ m. The resource
passed to the high child is σ m = 2 (m - ρ m), not its density.
The h(p-d) term in the mutual information cancels exactly. -/
theorem split_budget (hp : 0 < p) (hu : p ≤ 1/32) (hm : 0 < m) (hl : m ≤ p)
    (hd : d = p-ρ*m) :
    I p d+(cap (p-d) (ρ*m)+cap (p+d) (σ*m))/2 ≤ cap p m := by
  have hd' : 3*p/4 ≤ d := by rw [hd,ρ]; linarith
  have hd'' : d ≤ p := by rw [hd,ρ]; linarith
  have hd₀ : 0 < d := by linarith
  have hy : 0 < p+d := by positivity
  have hz : 0 < 1-(p+d) := by linarith
  have h₀ := mul_le_mul_of_nonneg_left (log_le_log hd₀ hd'') hd₀.le
  have h₁ := tangent (by linarith : 0 ≤ 1-p) (by norm_num : (0:ℝ)<1)
  rw [log_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos hz) hz.le
  have h₃ : 1/3 ≤ log (p+d)-log p := by
    have hh := log_le_sub_one_of_pos (div_pos hp hy)
    rw [log_div hp.ne' hy.ne'] at hh
    have ht : p/(p+d) ≤ 2/3 := (div_le_iff₀ hy).mpr (by linarith)
    linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ hm.le
  have h₅ : (p+d)^2 ≤ 8*d^2 := by
    have ha := mul_self_le_mul_self hy.le (show p+d ≤ 7*d/3 by linarith)
    linarith only [ha,sq_nonneg d]
  have h₆ : p-d = ρ*m := by linarith
  have h₇ := congrArg (· * log p) h₆
  unfold I J H cap
  rw [h₆]
  unfold Law.h at h₁ ⊢
  unfold ρ σ at *
  linarith only [h₀,h₁,h₂,h₄,h₅,h₆,h₇,hm,congrArg (· * p) hd,congrArg (· * d) hd,
    congrArg (· * m) hd]

def barrier (j : ℕ) (m : ℝ) := (m^γ-Q^j*m^ξ)/256

private theorem propagate (j : ℕ) (hm : 0 < m) :
    2*θ₀*barrier (j+1) m ≤ barrier j (ρ*m)+barrier j (σ*m) := by
  have h₁ := mul_le_mul_of_nonneg_right powers.1 (rpow_nonneg hm.le γ)
  have h₂ := mul_le_mul_of_nonneg_right powers.2
    (mul_nonneg (pow_nonneg q_nn j) (rpow_nonneg hm.le ξ))
  unfold barrier
  rw [pow_succ,mul_rpow rho_pos.le hm.le,mul_rpow rho_pos.le hm.le,
    mul_rpow sigma_pos.le hm.le,mul_rpow sigma_pos.le hm.le]
  linarith only [h₁,h₂]

private theorem start (ad : Admissible V θ₀) (hp : 0 < p) (hu : p ≤ 1/16) :
    p/8 ≤ V p 0 := by
  have hs := ad.seed (show valid p from ⟨hp.le,by linarith⟩)
  rw [rare,min_eq_left (by linarith : p ≤ 1-p)] at hs
  linarith

/-- At each finite induction depth choose a witness cost, which can
vary with the depth. In particular this need not be the cap itself. -/
theorem descend (ad : Admissible V θ₀) (j : ℕ) (hp : 0 < p) (hu : p ≤ 1/16)
    (hm : 0 < m) (hl : m ≤ p) :
    ∃ c, 0 ≤ c ∧ c ≤ cap p m ∧ barrier j m ≤ V p c := by
  induction j generalizing p m with
  | zero =>
    refine ⟨0,le_rfl,(edge hp hu hm hl).1,?_⟩
    have ha := rpow_le_rpow_of_exponent_ge hm (by linarith : m ≤ 1)
      (by norm_num [ξ,γ] : ξ ≤ γ)
    rw [barrier,pow_zero,one_mul]
    linarith only [ha,start ad hp hu,hp]
  | succ j ih =>
    rcases le_total (1/32) p with hr|hr
    · refine ⟨0,le_rfl,(edge hp hu hm hl).1,?_⟩
      have ha := rpow_le_one hm.le (by linarith : m ≤ 1) (by norm_num [γ] : 0 ≤ γ)
      have hb := mul_nonneg (pow_nonneg q_nn (j+1)) (rpow_nonneg hm.le ξ)
      rw [barrier]
      linarith only [ha,hb,start ad hp hu,hr]
    let d := p-ρ*m
    have hd : 0 ≤ d := by unfold d ρ; linarith
    have hd' : d ≤ p := by unfold d ρ; linarith
    have hs : Split p d := ⟨hd,hd',by linarith⟩
    have hρ := mul_pos rho_pos hm
    have hσ := mul_pos sigma_pos hm
    have hl₁ : ρ*m ≤ p-d := by unfold d; linarith
    have hl₂ : σ*m ≤ p+d := by unfold d ρ σ; linarith
    have h₁ : p-d ≤ 1/16 := by linarith
    have h₂ : p+d ≤ 1/16 := by linarith
    obtain ⟨x,hx,hx',bx⟩ := ih (hρ.trans_le hl₁) h₁ hρ hl₁
    obtain ⟨y,hy,hy',by'⟩ := ih (hσ.trans_le hl₂) h₂ hσ hl₂
    let c := I p d+(x+y)/2
    have hc : 0 ≤ c := by unfold c; linarith only [hx,hy,hs.I_nn]
    have hc' : c ≤ cap p m := by
      unfold c
      linarith only [hx',hy',split_budget hp hr hm hl (show d=p-ρ*m from rfl)]
    have ht : c+d*log 2 ≤ H p := by
      linarith only [hc',(edge hp hu hm hl).2,
        mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ)≤2))]
    have step := ad.split hs hx hy (C := c) rfl ht
      (hx'.trans (cap_le (hρ.trans_le hl₁) h₁ hρ hl₁))
      (hy'.trans (cap_le (hσ.trans_le hl₂) h₂ hσ hl₂))
    refine ⟨c,hc,hc',?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2*θ₀ by norm_num [θ₀])
    linarith only [step,propagate j hm,bx,by']

/-- The cap is used only through the endpoint comparison. The limit
is of scalars, not of a sequence of costs or of potential evaluations. -/
theorem at_top (ad : Admissible V θ₀) (hp : 0 < p) (hu : p ≤ 1/16) :
    p^γ/256 ≤ V p (H p) := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one q_nn (by norm_num [Q] : Q < 1)
  have ht : Tendsto (fun j : ℕ => barrier j p) atTop (𝓝 (p^γ/256)) := by
    simpa only [barrier,zero_mul,sub_zero] using
      (tendsto_const_nhds (x := p^γ) |>.sub (hq.mul_const (p^ξ))).div_const 256
  apply le_of_tendsto' ht
  intro j
  obtain ⟨c,hc,hh,hb⟩ := descend ad j hp hu hp le_rfl
  exact hb.trans (ad.top ⟨hp.le,by linarith⟩ hc (hh.trans (cap_le hp hu hp le_rfl)))

theorem forced (ad : Admissible V θ₀) (pay : Short V θ₀ h f) :
    θ₀^f*(dy (8*h+5))^γ ≤ dy (2*(8*h)+8) := by
  let D := dy (8*h)
  let p := dy (8*h+5)
  have hD : 0 < D := dy_pos _
  have hp : 0 < p := dy_pos _
  have hD' : D ≤ 1 := (dy_anti (Nat.zero_le (8*h))).trans (by simp [dy])
  have he : p = D/32 := by
    unfold p D; rw [dy_add]; norm_num [dy]; ring
  have hu : p ≤ 1/16 := by linarith
  have hv : valid p := ⟨hp.le,by linarith⟩
  have hr : rare p = p := min_eq_left (by linarith)
  have hpay := pay (M := 2*D) (c := 1) hv (by positivity) (by norm_num)
    (by rw [mul_one]) (by rw [hr,he]; change 2*D*(D/32) ≤ D^2*1/16; apply le_of_eq; ring)
  have hθ : 0 ≤ θ₀^f := pow_nonneg (by norm_num [θ₀]) _
  have h₁ := mul_le_mul_of_nonneg_left (at_top ad hp hu) (show 0 ≤ D*θ₀^f by positivity)
  have hd : dy (2*(8*h)+8) = D^2/256 := by
    rw [two_mul,dy_add,dy_add]
    change D*D*dy 8 = D^2/256
    norm_num [dy]; ring
  rw [hd]
  apply le_of_mul_le_mul_left _ hD
  change 2*D*(8*θ₀^f*V p (H p)) ≤ D^3/4096*1 at hpay
  change D*(θ₀^f*p^γ) ≤ D*(D^2/256)
  linarith only [h₁,hpay]

theorem short_floor (ad : Admissible V θ₀) (pay : Short V θ₀ h f) :
    a*((2-γ)*(8*(h:ℝ))+8-5*γ) ≤ f := by
  have hp : 0 < θ₀ := by norm_num [θ₀]
  have ht : 0 < -log θ₀ := neg_pos.mpr (log_neg hp (by norm_num [θ₀]))
  have hh := log_le_log (mul_pos (pow_pos hp f) (rpow_pos_of_pos (dy_pos _) _)) (forced ad pay)
  rw [log_mul (by positivity) (rpow_pos_of_pos (dy_pos _) _).ne',log_pow,
    log_rpow (dy_pos _),dy,dy,log_div one_ne_zero (by positivity),
    log_div one_ne_zero (by positivity),log_one,log_pow,log_pow] at hh
  push_cast at hh
  rw [a,cost,div_mul_eq_mul_div,div_le_iff₀ ht]
  linarith only [hh]

def floorPrice := (6-2*γ)*a+6*b

/-- The comparator multiplicities, both rates, the two other height
tests, the radix and the cost/packet interface are all fixed here. -/
theorem price_floor (ad : Admissible V θ₀) (hh : 1 ≤ h) (pay : Short V θ₀ h f)
    (full : θ₀^u ≤ dy (16*h+20)) (order : φ₀^w ≤ dy (16*h+18)) :
    floorPrice < (2*(f:ℝ)+u+3*w)/(8*h-4) := by
  have h₁ := short_floor ad pay
  have h₂ := (comp_iff u _).mpr full
  have h₃ := (ord_iff w _).mpr order
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  push_cast at h₂ h₃
  rw [floorPrice,lt_div_iff₀ (by linarith : (0:ℝ) < 8*h-4)]
  unfold γ at h₁ ⊢
  linarith only [h₁,h₂,h₃,comp_price.1,ord_price.1]

theorem floor_interval :
    6497348829018301/100000000000000 < floorPrice ∧
    floorPrice < 6497348829018303/100000000000000 := by
  unfold floorPrice γ
  constructor <;> linarith only [comp_price.1,comp_price.2,ord_price.1,ord_price.2]

end
end AKS701.Refined.Branch
