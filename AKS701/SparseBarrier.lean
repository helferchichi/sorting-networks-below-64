import AKS701.BitPrices
import AKS701.CertTools

/-!
# An obstruction at the sparse endpoint of the one-product test

Allow arbitrary factors U and Z in the same product test. No continuity,
concavity or asymptotic expansion is imposed on Z: it need only lie
between zero and the entropy. The leading power of U forces a lower
bound on the price of this test, not on the depth of a sorting network.
-/
namespace AKS701.Law.SparseBarrier
open Real Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000
variable {U Z : ℝ → ℝ} {θ α m q δ t p b : ℝ}

def Test (U Z : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∀ p d : ℝ, Split p d →
    (U (p-d)+U (p+d))*(Z (p-d)+Z (p+d)+B₀ p d) ≤
      4*θ^2*U p*(Z p+H p-d*log 2)

def Admissible (Z : ℝ → ℝ) : Prop := ∀ x, valid x → 0 ≤ Z x ∧ Z x ≤ H x

/-- Scaling is required only at the sparse end. This allows lower-order
corrections such as subtracting a fixed multiple of X. -/
def Exponent (U : ℝ → ℝ) (α : ℝ) : Prop :=
  (∀ᶠ x : ℝ in 𝓝[>] 0, 0 < U x) ∧
  ∀ u : ℝ, 0 ≤ u → u ≤ 2 →
    Tendsto (fun x => U (u*x)/U x) (𝓝[>] 0) (𝓝 (u^α))

private theorem rescale (ha : 0 < α) (hl : α < 1) (c u : ℝ)
    (hu : 0 ≤ u) (hv : u ≤ 2) :
    Tendsto (fun x : ℝ => ((X (u*x))^α-c*X (u*x))/x^α) (𝓝[>] 0) (𝓝 (u^α)) := by
  have hp : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hr : Tendsto (fun x : ℝ => u*(1-u*x)) (𝓝[>] 0) (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub ((tendsto_const_nhds (x := u)).mul hp))
  have hpow := hp.rpow_const (Or.inr (sub_pos.mpr hl).le)
  rw [zero_rpow (sub_pos.mpr hl).ne'] at hpow
  have hlim := (hr.rpow_const (Or.inr ha.le)).sub
    ((tendsto_const_nhds (x := c)).mul (hpow.mul hr))
  rw [zero_mul,mul_zero,sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with x hx
  have hn : 0 ≤ u*(1-u*x) :=
    mul_nonneg hu (by nlinarith [hx.1,hx.2])
  have hde : X (u*x) = x*(u*(1-u*x)) := by unfold X; ring
  simp only [hde,mul_rpow hx.1.le hn,rpow_sub hx.1,rpow_one]
  have hx' := (rpow_pos_of_pos hx.1 α).ne'
  field_simp

/-- A correction by any multiple of X leaves the sparse exponent unchanged. -/
theorem corrected_power (ha : 0 < α) (hl : α < 1) (c : ℝ) :
    Exponent (fun x => (X x)^α-c*X x) α := by
  have h₁ := rescale ha hl c 1 (by norm_num) (by norm_num)
  simp only [one_mul,one_rpow] at h₁
  constructor
  · filter_upwards [h₁.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      self_mem_nhdsWithin] with x hx hx'
    change 0 < x at hx'
    exact (div_pos_iff_of_pos_right (rpow_pos_of_pos hx' α)).mp hx
  · intro u hu hv
    have hd := (rescale ha hl c u hu hv).div h₁ one_ne_zero
    rw [div_one] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    exact div_div_div_cancel_right₀ (rpow_pos_of_pos hx α).ne' _ _

/-- The exponent and admissibility assumptions actually hold for the new factors. -/
theorem new_factors : Exponent A₀ (7/9) ∧ Admissible Y := by
  have hA : A₀ = fun p => (X p)^((7:ℝ)/9)-(3/8)*X p := by
    funext p; unfold A₀; ring
  rw [hA]
  exact ⟨corrected_power (by norm_num) (by norm_num) _,fun _ hp => ⟨hp.Y_nn,hp.Y_le⟩⟩

private theorem headroom {a c : ℝ} (hac : a < c) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, a*(h x+x) < c*(h x-x) := by
  have ht := tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-((a+c)/(c-a))))
  filter_upwards [ht,self_mem_nhdsWithin] with x hx hpos
  change 0 < x at hpos
  change log x < -((a+c)/(c-a)) at hx
  have hh := (div_lt_iff₀ (sub_pos.mpr hac)).mp
    (show (a+c)/(c-a) < -log x by linarith)
  unfold h; linarith only [mul_lt_mul_of_pos_left hh hpos]

private theorem entropy_cap (hp : valid p) : H p ≤ h p + p := by
  have hr := tangent hp.flip.1 (by norm_num : (0:ℝ) < 1)
  rw [log_one] at hr
  unfold H; linarith

private theorem shrink {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 2) (hp : 0 ≤ p) :
    u*(h p-p) ≤ h (u*p) := by
  have hlog : log u ≤ 1 := by
    rcases hu.eq_or_lt with hu|hu
    · rw [← hu, log_zero]; norm_num
    linarith [log_le_sub_one_of_pos hu]
  have ht : -u ≤ h u := by unfold h; nlinarith
  rw [Cert.h_mul]
  linarith only [mul_le_mul_of_nonneg_left ht hp]

private theorem entropy_bonus (hs : Split p (t*p)) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1+t)*(h p-p) ≤ B₀ p (t*p) := by
  have h₁ := shrink (by linarith : 0 ≤ 1-t) (by linarith) hs.valid.1
  have h₂ := shrink (by linarith : 0 ≤ 2*t) (by linarith) hs.valid.1
  have hv := hs.high.flip
  have h₃ : 0 ≤ h (1-(p+t*p)) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hv.1) (log_nonpos hv.1 hv.2)
  rw [show (1-t)*p = p-t*p by ring] at h₁
  rw [mul_assoc (2:ℝ) t p,Cert.h_twice] at h₂
  unfold B₀ J
  linarith only [h₁,h₂,h₃]

private def Low (Z : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ x : ℝ, 0 ≤ x → x < a → b*h x ≤ Z x

/-- If the putative contraction is too small, any lower estimate b·h
for Z near zero improves to (b+δ)·h on a possibly shorter interval. -/
private theorem boost (htest : Test U Z θ) (hz : Admissible Z)
    (ht : 0 ≤ t) (hu : t ≤ 1) (hm : 0 < m) (hd : 0 < δ)
    (hgap : 4*θ^2*(1+δ) < m*(1+t))
    (hr : ∀ᶠ x : ℝ in 𝓝[>] 0,
      0 < U x ∧ m*U x ≤ U ((1-t)*x)+U ((1+t)*x))
    (hb : 0 ≤ b) (hlo : Low Z b) : Low Z (b+δ) := by
  obtain ⟨a,ha,hlo⟩ := hlo
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, (b+δ)*h x ≤ Z x := by
    filter_upwards [hr,headroom hgap,headroom (by norm_num : (0:ℝ) < 1),
      Ioo_mem_nhdsGT (show (0:ℝ) < min (a/2) (1/2) by positivity)]
        with x hU hg hx hsmall
    obtain ⟨hp,hup⟩ := hsmall
    obtain ⟨hl,hh⟩ := lt_min_iff.mp hup
    have ht' := mul_le_mul_of_nonneg_right hu hp.le
    have hs : Split x (t*x) := ⟨by positivity, by linarith, by linarith⟩
    have hd₁ := hlo (x-t*x) hs.low.1 (by linarith [hs.1])
    have hd₂ := hlo (x+t*x) hs.high.1 (by linarith)
    have h₁ := shrink (by linarith : 0 ≤ 1-t) (by linarith) hp.le
    have h₂ := shrink (by linarith : 0 ≤ 1+t) (by linarith) hp.le
    rw [show (1-t)*x = x-t*x by ring] at h₁
    rw [show (1+t)*x = x+t*x by ring] at h₂
    have hxx : 0 < h x-x := by linarith only [hx]
    have hsum : (1+b)*(1+t)*(h x-x) ≤ Z (x-t*x)+Z (x+t*x)+B₀ x (t*x) := by
      have hsl := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hu)) hxx.le
      linarith only [hd₁,hd₂,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb,
        entropy_bonus hs ht hu,hsl]
    obtain ⟨hpos,hratio⟩ := hU
    rw [show (1-t)*x = x-t*x by ring,show (1+t)*x = x+t*x by ring] at hratio
    have hmul := mul_le_mul hratio hsum (by positivity) ((by positivity : 0 ≤ m*U x).trans hratio)
    have htop : m*(1+t)*(h x-x)*(1+b) ≤ 4*θ^2*(Z x+h x+x) := by
      have hj : Z x+H x-t*x*log 2 ≤ Z x+h x+x := by
        linarith [entropy_cap hs.valid,mul_nonneg hs.1 (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
      have H₁ := hmul.trans ((htest x (t*x) hs).trans
        (mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*θ^2*U x by positivity)))
      apply le_of_mul_le_mul_left _ hpos
      linarith only [H₁]
    have hg' := (mul_lt_mul_of_pos_right hg (by positivity : 0 < 1+b)).trans_le htop
    have hmore : (b+δ)*h x+h x+x ≤ (1+δ)*(h x+x)*(1+b) := by
      have hx' : 0 ≤ h x := by linarith
      linarith only [mul_nonneg (add_nonneg hb hd.le) hp.le,
        mul_nonneg (mul_nonneg hd.le hb) (add_nonneg hx' hp.le)]
    have hlast := mul_le_mul_of_nonneg_left hmore (show 0 ≤ 4*θ^2 by positivity)
    have htt : 4*θ^2*((b+δ)*h x) < 4*θ^2*Z x := by linarith only [hg',hlast]
    exact (lt_of_mul_lt_mul_left htt (by positivity)).le
  obtain ⟨u,hu',hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  refine ⟨u,hu',fun x hx hx' => ?_⟩
  rcases hx.eq_or_lt with hx|hx
  · subst x; simpa [h] using (hz 0 (by norm_num [valid])).1
  exact hq ⟨hx,hx'⟩

/-- Only a power law for U is needed. In particular Z/h need not have
a limit or even be monotone. -/
theorem necessary (htest : Test U Z θ) (hz : Admissible Z) (he : Exponent U α)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    ((1-t)^α+(1+t)^α)*(1+t) ≤ 4*θ^2 := by
  by_contra! hbad
  have ht' : 0 < 1+t := by linarith
  obtain ⟨m,hm',hm⟩ := exists_between ((div_lt_iff₀ ht').mpr hbad)
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm'
  have hlim := (he.2 (1-t) (by linarith) (by linarith)).add
    (he.2 (1+t) (by linarith) (by linarith))
  have hr : ∀ᶠ x : ℝ in 𝓝[>] 0,
      0 < U x ∧ m*U x ≤ U ((1-t)*x)+U ((1+t)*x) := by
    filter_upwards [he.1,hlim.eventually (lt_mem_nhds hm)] with x hx hratio
    refine ⟨hx,(lt_div_iff₀ hx).mp ?_ |>.le⟩
    rw [add_div]
    exact hratio
  have hlt := (div_lt_iff₀ ht').mp hm'
  let δ := (m*(1+t)-4*θ^2)/(4*θ^2+1)
  have hd : 0 < δ := div_pos (by linarith) (by positivity)
  have hg : 4*θ^2*(1+δ) < m*(1+t) := by
    have ha : δ*(4*θ^2+1) = m*(1+t)-4*θ^2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hd,ha]
  have hall (n : ℕ) : Low Z (n*δ) := by
    induction n with
    | zero =>
      refine ⟨1,by norm_num,fun x hx hu' => ?_⟩
      simpa using (hz x ⟨hx,hu'.le⟩).1
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact boost htest hz ht hu hm0 hd hg hr (by positivity) ih
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ)
  obtain ⟨u,hu',hlo⟩ := hall n
  obtain ⟨x,hx,hs⟩ := ((headroom (by norm_num : (0:ℝ)<1)).and
    (Ioo_mem_nhdsGT (by positivity : (0:ℝ) < min u 1))).exists
  have hx₁ : 0 < x := hs.1
  have hx₂ := lt_min_iff.mp hs.2
  have hv : valid x := ⟨hx₁.le,hx₂.2.le⟩
  have hy := (hlo x hx₁.le hx₂.1).trans ((hz x hv).2.trans (entropy_cap hv))
  linarith only [hx,hy,mul_lt_mul_of_pos_right ((div_lt_iff₀ hd).mp hn)
    (show 0 < h x by linarith)]

/-! A single split, t = 31/32, suffices to exclude an interval of
exponents. The exponential tilt also pays for the decrease of 5-α. -/

private theorem tilt {x a r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) (ha : r ≤ x^a) (α : ℝ) :
    r*(1+(log x-1/16)*(α-a))*exp ((α-a)/16) ≤ x^α := by
  have h := add_one_le_exp ((log x-1/16)*(α-a))
  rw [rpow_def_of_pos hx] at ha ⊢
  calc
    _ ≤ r*exp ((log x-1/16)*(α-a))*exp ((α-a)/16) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [h]) hr)
        (exp_pos _).le
    _ = r*exp (log x*(α-a)) := by
      rw [mul_assoc,← exp_add,show (log x-1/16)*(α-a)+(α-a)/16 = log x*(α-a) by ring]
    _ ≤ exp (log x*a)*exp (log x*(α-a)) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
    _ = exp (log x*α) := by rw [← exp_add]; congr 1; ring

private theorem both {a u v : ℝ} (ha : a ≤ α)
    (hu : 0 ≤ u) (hu' : u ≤ 1/10) (hv : 17/10 ≤ v)
    (h₁ : u ≤ (1/32:ℝ)^a) (h₂ : v ≤ (63/32:ℝ)^a) :
    (u+v)*exp ((α-a)/16) ≤ (1/32:ℝ)^α+(63/32:ℝ)^α := by
  have hL : -5 ≤ log (1/32:ℝ) := by
    rw [show (1/32:ℝ) = ((2:ℝ)^5)⁻¹ by norm_num,log_inv,log_pow]
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hR : 2/5 ≤ log (63/32:ℝ) := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (63/32:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have hd : 0 ≤ u*(log (1/32:ℝ)-1/16)+v*(log (63/32:ℝ)-1/16) := by
    linarith only [hu',hv,mul_le_mul_of_nonneg_left hL hu,
      mul_le_mul_of_nonneg_left hR (by linarith : 0 ≤ v)]
  have h₃ := mul_nonneg (mul_nonneg hd (sub_nonneg.mpr ha)) (exp_pos ((α-a)/16)).le
  linarith only [h₃,tilt (by norm_num) hu h₁ α,tilt (by norm_num) (by linarith) h₂ α]

private theorem charge (htest : Test U Z θ) (hz : Admissible Z) (he : Exponent U α)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (a u v q k : ℝ)
    (ha : a ≤ α) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/10) (hv : 17/10 ≤ v)
    (h₁ : u ≤ (1/32:ℝ)^a) (h₂ : v ≤ (63/32:ℝ)^a)
    (hq : 0 < q) (hc : 4*q^2 < (u+v)*(63/32))
    (hk : 10 ≤ k) (hl : k*(-log q) < log 2) :
    (5-a)*k < (5-α)*Grouped.cost θ := by
  have hn := necessary htest hz he (t := 31/32) (by norm_num) (by norm_num)
  rw [show (1:ℝ)-31/32 = 1/32 by norm_num,show (1:ℝ)+31/32 = 63/32 by norm_num] at hn
  have hm : q^2*exp ((α-a)/16) < θ^2 := by
    linarith only [hn,mul_lt_mul_of_pos_right hc (exp_pos ((α-a)/16)),
      both ha hu hu' hv h₁ h₂]
  have hp : 0 < θ := by
    by_contra! h
    rw [le_antisymm h hθ] at hm
    exact (not_lt.mpr (by simpa using (show 0 ≤ q^2*exp ((α-a)/16) by positivity))) hm
  have hx := log_lt_log (by positivity) hm
  rw [log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_pow] at hx
  push_cast at hx
  have hr : -log θ < -log q-(α-a)/32 := by linarith only [hx]
  have hpos : 0 < 5-a := by linarith
  have hw : log 2 ≤ (5-a)*k/32 := by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num),
      mul_le_mul_of_nonneg_right (by linarith : 4 ≤ 5-a) (by linarith : 0 ≤ k)]
  rw [Grouped.cost,← mul_div_assoc,lt_div_iff₀ (neg_pos.mpr (log_neg hp hθ'))]
  linarith only [mul_lt_mul_of_pos_left hr (show 0 < (5-a)*k from mul_pos hpos (by linarith)),
    mul_lt_mul_of_pos_left hl hpos,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr ha)]

private theorem root {x r : ℝ} (i j : ℕ) (hj : j ≠ 0) (hx : 0 ≤ x)
    (h : r^j ≤ x^i) : r ≤ x^((i:ℝ)/j) := by
  apply le_of_pow_le_pow_left₀ hj (rpow_nonneg hx _)
  rw [← rpow_mul_natCast hx,div_mul_cancel₀ _ (by exact_mod_cast hj : (j:ℝ) ≠ 0),rpow_natCast]
  exact h

/-- Raising the exponent to 0.793 or higher already precludes the new
price, regardless of the choice of entropy correction Z. -/
theorem price_793 (htest : Test U Z θ) (hz : Admissible Z) (he : Exponent U α)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (ha : 793/1000 ≤ α) :
    6531/100 < (5-α)*Grouped.cost θ+6*Grouped.b := by
  have h := charge htest hz he hθ hθ' (793/1000) (64034/1000000)
    (1711169/1000000) (934736/1000000) (1027/100) ha (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by apply root 793 1000 (by decide) (by norm_num); norm_num)
    (by apply root 793 1000 (by decide) (by norm_num); norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      have hw := log_lt_log (show (0:ℝ)<1 by norm_num)
        (by norm_num : (1:ℝ) < (934736/1000000:ℝ)^1027 * 2^100)
      rw [log_one,log_mul (by positivity) (by positivity),log_pow,log_pow] at hw
      push_cast at hw
      linarith only [hw])
  linarith only [h,Grouped.ord_price.1]

/-- In particular a four-fifths power, even with arbitrarily chosen
lower-order terms satisfying these hypotheses, would miss 66. -/
theorem price_four_fifths (htest : Test U Z θ) (hz : Admissible Z) (he : Exponent U α)
    (hθ : 0 ≤ θ) (hθ' : θ < 1) (ha : 4/5 ≤ α) :
    6645/100 < (5-α)*Grouped.cost θ+6*Grouped.b := by
  have h := charge htest hz he hθ hθ' (4/5) (1/16)
    (17193/10000) (93647/100000) (264/25) ha (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by apply root 4 5 (by decide) (by norm_num); norm_num)
    (by apply root 4 5 (by decide) (by norm_num); norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by
      have hw := log_lt_log (show (0:ℝ)<1 by norm_num)
        (by norm_num : (1:ℝ) < (93647/100000:ℝ)^264 * 2^25)
      rw [log_one,log_mul (by positivity) (by positivity),log_pow,log_pow] at hw
      push_cast at hw
      linarith only [hw])
  linarith only [h,Grouped.ord_price.1]

end
end AKS701.Law.SparseBarrier

/-- info: 'AKS701.Law.SparseBarrier.corrected_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.SparseBarrier.corrected_power

/-- info: 'AKS701.Law.SparseBarrier.new_factors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.SparseBarrier.new_factors

/-- info: 'AKS701.Law.SparseBarrier.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.SparseBarrier.necessary

/-- info: 'AKS701.Law.SparseBarrier.price_793' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.SparseBarrier.price_793

/-- info: 'AKS701.Law.SparseBarrier.price_four_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms AKS701.Law.SparseBarrier.price_four_fifths
