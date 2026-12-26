import AKS701.FaceAudit

/-!
# What changing the potential alone can save, at the separated rates

A companion result, not an input to the sorting proof. This is a lower
bound on a particular real-valued packet estimate. It does not bound the
depth of sorting networks from below. We allow an arbitrary function of
density, cost AND spread. Both child orientation charges and the new
parent charge are enforced. Only noiseless inequalities are needed.

Unlike the earlier one-step branching argument, the cost cap includes
a subtraction of the inherited resource m. This pays for the two
additional charges without changing the leading exponent.
-/
namespace AKS701.Separated.Limit
open Law Real Filter
open scoped Topology
open AKS701.Grouped (b cost ord_iff ord_price)
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 6000
variable {V : ℝ → ℝ → ℝ → ℝ} {p d m : ℝ} {h f u w : ℕ}

/-- These are sufficient assumptions for the obstruction, not necessary
conditions on sorting networks or even on other methods of compression. -/
structure Admissible (V : ℝ → ℝ → ℝ → ℝ) : Prop where
  seed : ∀ {p : ℝ}, valid p → rare p ≤ 8*V p 0 0
  top : ∀ {p c d : ℝ}, Split p d → 0 ≤ c → c+d*log 2 ≤ H p → V p c d ≤ V p (H p) 0
  split : ∀ {p d u v c l r : ℝ}, Split p d → Split (p-d) l → Split (p+d) r →
    0 ≤ u → 0 ≤ v → c = I p d+(u+v)/2 →
    c+d*log 2+Two.charge p d l r/2 ≤ H p →
    u+l*log 2 ≤ H (p-d) → v+r*log 2 ≤ H (p+d) →
    V (p-d) u l + V (p+d) v r ≤ 2*(θ₃*V p c d)

/-- Keep the real-valued short-packet test exactly as in fast_cost. -/
def Short (V : ℝ → ℝ → ℝ → ℝ) (h f : ℕ) : Prop :=
  Charged.Path.Short (fun p c => V p c 0) θ₃ h f

theorem actual : Admissible Two.best := by
  have hl : 18/500 ≤ log 2 := by linarith [log_two_gt_d9]
  refine ⟨fun h => Two.best_lo h,?_,?_⟩
  · intro p c d hs hc hb
    have h : c+18*Two.memo p d/500 ≤ H p+0 := by
      linarith only [hb,mul_le_mul_of_nonneg_right hl hs.1,
        show Two.memo p d ≤ d from min_le_left _ _]
    simpa using Two.best_noise hs.valid (η := 0) le_rfl hc hs.1 h
  · intro p d u v c l r hs hl' hr hu hv he hb h₁ h₂
    have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
    have hu' : u ≤ H (p-d)+0 := by linarith only [h₁,mul_nonneg hl'.1 hlog]
    have hv' : v ≤ H (p+d)+0 := by linarith only [h₂,mul_nonneg hr.1 hlog]
    simpa using Two.Sharp.contract_two Two.Sharp.Cert.compression_test (η := 0) le_rfl hs hu hv
      hl'.1 hr.1 he (by linarith only [hb]) hu' hv'

theorem actual_short (P : Shuttle.Param) : Short Two.best P.h P.fast := by
  intro p M c hp hm hc hv hs
  have he : P.r0 = dy (8*P.h) := by
    unfold Shuttle.Param.r0 Shuttle.Param.z; rw [← mul_assoc]; rfl
  have ha := Shuttle.fast_cost (Z := P) hp hm hc (by rwa [he]) (by rwa [he])
  rwa [Shuttle.Param.thin,he] at ha

def ρ : ℝ := 1/485
def σ : ℝ := 968/485
def γ : ℝ := 4401/4895
def ξ : ℝ := 449/500
def Q : ℝ := 1999/2000

private theorem rho_pos : 0 < ρ := by norm_num [ρ]
private theorem sigma_pos : 0 < σ := by norm_num [σ]
private theorem q_nn : 0 ≤ Q := by norm_num [Q]

/-- The lower rational supports sum to 1.865268444. -/
theorem powers : 2*θ₃ ≤ ρ^γ+σ^γ ∧ ρ^ξ+σ^ξ ≤ 2*θ₃*Q := by
  have h₁ : 3848588/1000000000 ≤ ρ^γ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4895:ℕ) ≠ 0) (rpow_nonneg rho_pos.le _)
    rw [← rpow_mul_natCast rho_pos.le,show γ*↑(4895:ℕ) = ↑(4401:ℕ) by norm_num [γ],
      rpow_natCast,ρ,div_pow,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have h₂ : 1861419856/1000000000 ≤ σ^γ := by
    apply le_of_pow_le_pow_left₀ (by decide : (4895:ℕ) ≠ 0) (rpow_nonneg sigma_pos.le _)
    rw [← rpow_mul_natCast sigma_pos.le,show γ*↑(4895:ℕ) = ↑(4401:ℕ) by norm_num [γ],
      rpow_natCast,σ,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have h₃ : ρ^ξ ≤ 3875/1000000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (500:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast rho_pos.le,show ξ*↑(500:ℕ) = ↑(449:ℕ) by norm_num [ξ],
      rpow_natCast,ρ,div_pow,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have h₄ : σ^ξ ≤ 1860031/1000000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (500:ℕ) ≠ 0) (by norm_num)
    rw [← rpow_mul_natCast sigma_pos.le,show ξ*↑(500:ℕ) = ↑(449:ℕ) by norm_num [ξ],
      rpow_natCast,σ,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  unfold θ₃ Q
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- The price of a marked position on either side is at most 2/3. -/
private theorem price_cap {x : ℝ} (hd : 0 ≤ d) (hx : d ≤ x) :
    Two.price x d ≤ 2/3 := by
  rcases hd.eq_or_lt with h|h
  · rw [Two.price,← h]; norm_num
  rw [Two.price,div_le_iff₀ (show 0 < 2*x+d by linarith)]; linarith

theorem charge_cap {l r : ℝ} (hs : Split p d) (hl : Split (p-d) l) (hr : Split (p+d) r) :
    Two.charge p d l r/2 ≤ 2*p/3 := by
  unfold Two.charge
  linarith only [mul_le_mul_of_nonneg_right (price_cap hs.1 hs.2.2) hl.1,
    mul_le_mul_of_nonneg_right (price_cap hs.1 hs.2.1) hr.1,hl.2.1,hr.2.1]

def cap (p m : ℝ) := -m*log p-m+p/4-4*p^2

theorem edge (hp : 0 < p) (hu : p ≤ 1/16) (hm : 0 < m) (hl : m ≤ p) :
    0 ≤ cap p m ∧ cap p m+p*log 2+2*p/3 ≤ H p := by
  have hlp : 0 ≤ -log p-1 := by
    have hlp := log_le_log hp hu
    rw [show (1:ℝ)/16 = (2^4:ℝ)⁻¹ by norm_num,log_inv,log_pow] at hlp
    push_cast at hlp
    linarith only [hlp,log_two_gt_d9]
  have h₁ := mul_le_mul_of_nonneg_left hu hp.le
  have h₂ := mul_nonneg hm.le hlp
  have h₃ := mul_le_mul_of_nonneg_right hl hlp
  have ha : 0 < 1-p := by linarith
  have h₄ := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos ha) ha.le
  have h₅ := mul_le_mul_of_nonneg_left log_two_lt_d9.le hp.le
  unfold cap H Law.h
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hp,sq_nonneg p]

private theorem cap_le {c : ℝ} (hp : 0 < p) (hu : p ≤ 1/16) (hm : 0 < m)
    (hl : m ≤ p) (hs : Split p d) (hc : c ≤ cap p m) : c+d*log 2 ≤ H p := by
  linarith only [hp,hc,(edge hp hu hm hl).2,
    mul_le_mul_of_nonneg_right hs.2.1 (log_nonneg (by norm_num : (1:ℝ)≤2))]

/-- A small child inherits all its density as resource. The large
child gets twice the resource left, not all of its density. -/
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
    2*θ₃*barrier (j+1) m ≤ barrier j (ρ*m)+barrier j (σ*m) := by
  have h₁ := mul_le_mul_of_nonneg_right powers.1 (rpow_nonneg hm.le γ)
  have h₂ := mul_le_mul_of_nonneg_right powers.2
    (mul_nonneg (pow_nonneg q_nn j) (rpow_nonneg hm.le ξ))
  unfold barrier
  rw [pow_succ,mul_rpow rho_pos.le hm.le,mul_rpow rho_pos.le hm.le,
    mul_rpow sigma_pos.le hm.le,mul_rpow sigma_pos.le hm.le]
  linarith only [h₁,h₂]

private theorem start (ad : Admissible V) (hp : 0 < p) (hu : p ≤ 1/16) :
    p/8 ≤ V p 0 0 := by
  have hs := ad.seed (show valid p from ⟨hp.le,by linarith⟩)
  rw [rare,min_eq_left (by linarith : p ≤ 1-p)] at hs
  linarith

/-- Carry the actual next split chosen in each child. A cost or a
spread witnessing this inequality may depend on the truncation j. -/
theorem descend (ad : Admissible V) (j : ℕ) (hp : 0 < p) (hu : p ≤ 1/16)
    (hm : 0 < m) (hl : m ≤ p) :
    ∃ c d, 0 ≤ c ∧ c ≤ cap p m ∧ Split p d ∧ barrier j m ≤ V p c d := by
  induction j generalizing p m with
  | zero =>
    refine ⟨0,0,le_rfl,(edge hp hu hm hl).1,⟨le_rfl,hp.le,by linarith⟩,?_⟩
    have ha := rpow_le_rpow_of_exponent_ge hm (by linarith : m ≤ 1)
      (by norm_num [ξ,γ] : ξ ≤ γ)
    rw [barrier,pow_zero,one_mul]
    linarith only [ha,start ad hp hu,hp]
  | succ j ih =>
    rcases le_total (1/32) p with hr|hr
    · refine ⟨0,0,le_rfl,(edge hp hu hm hl).1,⟨le_rfl,hp.le,by linarith⟩,?_⟩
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
    obtain ⟨x,l,hx,hx',sl,bx⟩ := ih (hρ.trans_le hl₁) h₁ hρ hl₁
    obtain ⟨y,r,hy,hy',sr,by'⟩ := ih (hσ.trans_le hl₂) h₂ hσ hl₂
    let c := I p d+(x+y)/2
    have hc : 0 ≤ c := by unfold c; linarith only [hx,hy,hs.I_nn]
    have hc' : c ≤ cap p m := by
      unfold c
      linarith only [hx',hy',split_budget hp hr hm hl (show d=p-ρ*m from rfl)]
    have ht : c+d*log 2+Two.charge p d l r/2 ≤ H p := by
      linarith only [hc',(edge hp hu hm hl).2,charge_cap hs sl sr,
        mul_le_mul_of_nonneg_right hd' (log_nonneg (by norm_num : (1:ℝ)≤2))]
    have step := ad.split hs sl sr hx hy (c := c) rfl ht
      (cap_le (hρ.trans_le hl₁) h₁ hρ hl₁ sl hx')
      (cap_le (hσ.trans_le hl₂) h₂ hσ hl₂ sr hy')
    refine ⟨c,d,hc,hc',hs,?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2*θ₃ by norm_num [θ₃])
    linarith only [step,propagate j hm,bx,by']

theorem at_top (ad : Admissible V) (hp : 0 < p) (hu : p ≤ 1/16) :
    p^γ/256 ≤ V p (H p) 0 := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one q_nn (by norm_num [Q] : Q < 1)
  have ht : Tendsto (fun j : ℕ => barrier j p) atTop (𝓝 (p^γ/256)) := by
    simpa only [barrier,zero_mul,sub_zero] using
      (tendsto_const_nhds (x := p^γ) |>.sub (hq.mul_const (p^ξ))).div_const 256
  apply le_of_tendsto' ht
  intro j
  obtain ⟨c,d,hc,hh,hs,hb⟩ := descend ad j hp hu hp le_rfl
  exact hb.trans (ad.top hs hc (cap_le hp hu hp le_rfl hs hh))

theorem forced (ad : Admissible V) (pay : Short V h f) :
    θ₃^f*(dy (8*h+5))^γ ≤ dy (2*(8*h)+8) := by
  unfold Short Charged.Path.Short at pay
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
  have hθ : 0 ≤ θ₃^f := pow_nonneg (by norm_num [θ₃]) _
  have h₁ := mul_le_mul_of_nonneg_left (at_top ad hp hu) (show 0 ≤ D*θ₃^f by positivity)
  have hd : dy (2*(8*h)+8) = D^2/256 := by
    rw [two_mul,dy_add,dy_add]
    change D*D*dy 8 = D^2/256
    norm_num [dy]; ring
  rw [hd]
  apply le_of_mul_le_mul_left _ hD
  change 2*D*(8*θ₃^f*V p (H p) 0) ≤ D^3/4096*1 at hpay
  change D*(θ₃^f*p^γ) ≤ D*(D^2/256)
  linarith only [h₁,hpay]

theorem short_floor (ad : Admissible V) (pay : Short V h f) :
    a*((2-γ)*(8*(h:ℝ))+8-5*γ) ≤ f := by
  have hp : 0 < θ₃ := by norm_num [θ₃]
  have ht : 0 < -log θ₃ := neg_pos.mpr (log_neg hp (by norm_num [θ₃]))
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
theorem price_floor (ad : Admissible V) (hh : 1 ≤ h) (pay : Short V h f)
    (full : θ₃^u ≤ dy (16*h+20)) (order : φ₀^w ≤ dy (16*h+18)) :
    floorPrice < (2*(f:ℝ)+u+3*w)/(8*h-4) := by
  have h₁ := short_floor ad pay
  have h₂ := (comp_iff u _).mpr full
  have h₃ := (ord_iff w _).mpr order
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  push_cast at h₂ h₃
  rw [floorPrice,lt_div_iff₀ (by linarith : (0:ℝ) < 8*h-4)]
  unfold γ at h₁ ⊢
  linarith only [h₁,h₂,h₃,comp_price.1,ord_price.1]

theorem actual_floor (P : Shuttle.Param) :
    floorPrice < (2*(P.fast:ℝ)+P.full+3*P.polar)/(8*P.h-4) :=
  price_floor actual (by have := P.base; omega) (actual_short P) P.card.full_ok P.card.order_ok

theorem floor_interval :
    638662673492368/10000000000000 < floorPrice ∧
    floorPrice < 638662673492369/10000000000000 := by
  unfold floorPrice γ
  constructor <;> linarith only [comp_price.1,comp_price.2,ord_price.1,ord_price.2]

/-- Conditional headroom, not a universal lower bound. -/
theorem remaining :
    18047809818/10000000000000 < coefficient-floorPrice ∧
    coefficient-floorPrice < 18047809819/10000000000000 := by
  unfold coefficient floorPrice γ
  constructor <;> linarith only [comp_price.1,comp_price.2]

#check actual
#check actual_short
#check price_floor
#check actual_floor
#check floor_interval
#check remaining
#print axioms actual
#print axioms actual_short
#print axioms price_floor
#print axioms actual_floor
#print axioms floor_interval
#print axioms remaining

end
end AKS701.Separated.Limit
