import AKS701.TwoAudit

/-!
# A sharp distinction between a shared support and the score itself

Fix one interior (p,d). Permit arbitrary fees no larger than the actual
charge and a different fee at every feasible (l,r). Require only a common
positive multiplier at that one point, not on an entire cell. The old
certificate meets this condition at 0.9327. No such multiplier works at
any nonnegative factor at most 0.9326945, even before tangent rounding.
This is not a lower bound on the actual potential, let alone on networks.
-/
namespace AKS701.Separated.Shared
open Law Law.Two Real Finset
open AKS701.Law.Cert (Q M v qp good log_bounds v_nn lineX)
open AKS701.Law.Two.Cert (first second K R_four R_nn Witness Cover boxOK run
  cut fraction cap_upper from_pair affineF affineZ Bound F Z memL memR lower_tags
  debit ok_g upper checked)
open AKS701.Grouped (cost b ord_price)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 4000
variable {θ p d x g l z : ℝ} {i s t : ℕ}

/-- At a fixed parent, a single g must work before the memories are known. -/
def Supports (θ g p d l r : ℝ) : Prop :=
  ∃ q, q ≤ charge p d l r ∧
    ∀ u : ℝ, 0 ≤ u →
      u*(g*first p d + second p d+18*(l+r)-500*q) ≤
        u^2*A₂ p + 4*g*θ^2*(K p d-250*q)

def SharedAt (θ p d : ℝ) : Prop :=
  ∃ g : ℝ, 0 < g ∧ ∀ l r : ℝ,
    0 ≤ l → l ≤ 16*X (p-d)/25 → 0 ≤ r → r ≤ 16*X (p+d)/25 →
    Supports θ g p d l r

def p₀ : ℝ := 230/4096
def d₀ : ℝ := 152/4096
def l₀ := 16*X (p₀-d₀)/25
def r₀ := 16*X (p₀+d₀)/25

section
variable {j : ℕ} {r : Witness} {c : Cover}

theorem common_box (hk : boxOK r i j s t = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : SharedAt θ₂ p (p*x) := by
  simp only [boxOK,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨ht,hr⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hk
  refine ⟨v r.g,ok_g hr,?_⟩
  intro l h hl₀ hl₁ hh₀ hh₁
  obtain ⟨a,ha,he⟩ := fraction hl₀ (hl₁.trans
    (by linarith only [cap_upper r.z (p-p*x)] : 16*X (p-p*x)/25 ≤
      16*AKS701.Law.Cert.lineX r.z (p-p*x)/25))
  obtain ⟨b,hb,hf⟩ := fraction hh₀ (hh₁.trans
    (by linarith only [cap_upper r.w (p+p*x)] : 16*X (p+p*x)/25 ≤
      16*AKS701.Law.Cert.lineX r.w (p+p*x)/25))
  have hw := (from_pair h₁ ha hb).box (from_pair h₂ ha hb) (from_pair h₃ ha hb)
    (from_pair h₄ ha hb) (v_nn _) (affineF _ _ _) (affineZ _ _ _) hl hu hi hj
  simp only [Bound,F,Z,memL,memR,he,hf] at hw
  have hq := lower_tags ht hi hl hp hp'
  refine ⟨debit r l h,add_le_add (mul_le_mul_of_nonneg_right hq.1 hl₀)
    (mul_le_mul_of_nonneg_right hq.2 hh₀),?_⟩
  intro u hu
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [upper hr hs]) hu) (hw.2 u hu)

theorem common_cover (hk : run i j s t c = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : SharedAt θ₂ p (p*x) := by
  induction c generalizing i j s t with
  | leaf r => exact common_box hk hi hj hl hu hp hp' hs
  | vert m l r left right =>
    rw [run,Bool.and_eq_true] at hk
    rcases le_total p (cut m) with h|h
    · exact left hk.1 hi h hl hu
    · exact right hk.2 h hj hl hu
  | horiz m l r left right =>
    rw [run,Bool.and_eq_true] at hk
    rcases le_total x (cut m) with h|h
    · exact left hk.1 hi hj hl h
    · exact right hk.2 hi hj h hu

end

theorem shared_before : SharedAt θ₂ p₀ d₀ := by
  let x := d₀/p₀
  have he : p₀*x = d₀ := by norm_num [x,p₀,d₀]
  rw [← he]
  apply common_cover checked <;> norm_num [x,p₀,d₀,cut,v,M,Q,Split]

private def grid (k : ℕ) := (Q/4096)*k

private theorem ent (k l r : ℕ) (hg : good (grid k) = true)
    (hl : l*(Q*Q) ≤ grid k*Law.Cert.lo (grid k)*100000000000)
    (hr : grid k*Law.Cert.hi (grid k)*100000000000 ≤ r*(Q*Q)) :
    (l:ℝ)/100000000000 ≤ h ((k:ℝ)/4096) ∧ h ((k:ℝ)/4096) ≤ (r:ℝ)/100000000000 := by
  have hQ := qp
  have he : v (grid k) = (k:ℝ)/4096 := by norm_num [grid,v,Q]; ring
  obtain ⟨h₁,h₂⟩ := log_bounds hg
  rw [← he,h,neg_mul,neg_mul_eq_mul_neg]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (v_nn _)),
    (mul_le_mul_of_nonneg_left h₂ (v_nn _)).trans ?_⟩
  · unfold v
    rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast hl
  · unfold v
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast hr

private theorem pay_bounds :
    229.4547402 ≤ second p₀ d₀ ∧ K p₀ d₀ ≤ 123.687842 := by
  have a := ent 230 16170116627 16170116696 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have b := ent 3866 5454543453 5454543984 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have c := ent 78 7543029111 7543029191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := ent 4018 1886048939 1886049127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e := ent 382 22124902414 22124902666 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have f := ent 3714 8877096966 8877097812 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g := ent 304 19302355791 19302356105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  constructor
  · rw [second,show p₀-d₀ = 78/4096 by norm_num [p₀,d₀],
      show p₀+d₀ = 382/4096 by norm_num [p₀,d₀],
      show (1:ℝ)-78/4096 = 4018/4096 by norm_num,
      show (1:ℝ)-382/4096 = 3714/4096 by norm_num,
      show 2*d₀ = 304/4096 by norm_num [d₀]]
    unfold X
    linarith only [c.1,d.1,e.1,f.1,g.1]
  · rw [K,H,show 1-p₀ = 3866/4096 by norm_num [p₀]]
    have hm : memo p₀ d₀ ≤ 16*X p₀/25 := min_le_right _ _
    unfold p₀ d₀ X at hm ⊢
    linarith only [hm,a.2,b.2,log_two_gt_d9]

private theorem factor_lo {m : ℝ} (hp : valid p)
    (hw : (m+12*X p/125)^4 ≤ X p^3) : m ≤ A₂ p := by
  rw [A₂,le_sub_iff_add_le]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (R_nn hp.X_nn)
  change _ ≤ Two.Cert.R (X p)^4
  rw [R_four hp.X_nn]; exact hw

private theorem power_bounds :
    0.19743280159 ≤ first p₀ d₀ ∧ A₂ p₀ ≤ 0.10537138538 := by
  constructor
  · have h₁ := factor_lo (p := p₀-d₀) (m := 0.04873542917)
      (by norm_num [valid,p₀,d₀]) (by norm_num [X,p₀,d₀])
    have h₂ := factor_lo (p := p₀+d₀) (m := 0.14869737242)
      (by norm_num [valid,p₀,d₀]) (by norm_num [X,p₀,d₀])
    unfold first
    linarith only [h₁,h₂]
  · have hp : valid p₀ := by norm_num [valid,p₀]
    have hn := hp.X_nn
    rw [A₂,sub_le_iff_le_add]
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    change Two.Cert.R (X p₀)^4 ≤ _
    rw [R_four hn]; norm_num [X,p₀]

variable {j r : ℝ}

/-- Test u = g*j, then cancel g. The condition on j lets us use the
largest permissible fee. The resulting inequality is linear in g. -/
private theorem probe (hg : 0 < g) (ht : θ^2 ≤ 0.9326945^2)
    (h : Supports θ g p₀ d₀ l r) (hj : 2*0.9326945^2 ≤ j)
    (hk : 0 ≤ 123.687842-250*charge p₀ d₀ l r) :
    j*(g*0.19743280159 + 229.4547402 + 18*(l+r)-500*charge p₀ d₀ l r) ≤
      g*j^2*0.10537138538 + 4*0.9326945^2*(123.687842-250*charge p₀ d₀ l r) := by
  obtain ⟨q,hq,hh⟩ := h
  have hj' : 0 ≤ j := by linarith only [hj]
  have hm : j*(g*first p₀ d₀+second p₀ d₀+18*(l+r)-500*q) ≤
      g*j^2*A₂ p₀+4*θ^2*(K p₀ d₀-250*q) := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hh (g*j) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left power_bounds.1 (mul_nonneg hj' hg.le)
  have h₂ := mul_le_mul_of_nonneg_left pay_bounds.1 hj'
  have h₃ := mul_le_mul_of_nonneg_left power_bounds.2 (mul_nonneg hg.le (sq_nonneg j))
  have h₄ := mul_le_mul_of_nonneg_left pay_bounds.2 (sq_nonneg θ)
  have h₅ := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ 123.687842-250*q by linarith only [hk,hq])
  have h₆ := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hj)
  linarith only [hm,h₁,h₂,h₃,h₄,h₅,h₆]

theorem lower_price (hg : 0 < g) (ht : θ^2 ≤ 0.9326945^2)
    (h : Supports θ g p₀ d₀ l₀ 0) : 1128.015529 < g := by
  have hh := probe (j := 1.902006) hg ht h (by norm_num)
    (by norm_num [p₀,d₀,l₀,charge,price,X])
  unfold l₀ charge price X p₀ d₀ at hh
  linarith only [hh]

theorem upper_price (hg : 0 < g) (ht : θ^2 ≤ 0.9326945^2)
    (h : Supports θ g p₀ d₀ l₀ r₀) : g < 1128.011881 := by
  have hh := probe (j := 1.84956) hg ht h (by norm_num)
    (by norm_num [p₀,d₀,l₀,r₀,charge,price,X])
  unfold l₀ r₀ charge price X p₀ d₀ at hh
  linarith only [hh]

theorem shared_rate (ht : 0 ≤ θ) (ok : SharedAt θ p₀ d₀) : 0.9326945 < θ := by
  by_contra! he
  have hs := pow_le_pow_left₀ ht he 2
  obtain ⟨g,hg,h⟩ := ok
  have hl : 0 ≤ l₀ := by norm_num [l₀,p₀,d₀,X]
  have hr : 0 ≤ r₀ := by norm_num [r₀,p₀,d₀,X]
  have h₁ := lower_price hg hs (h l₀ 0 hl le_rfl le_rfl hr)
  have h₂ := upper_price hg hs (h l₀ r₀ hl le_rfl hr le_rfl)
  linarith only [h₁,h₂]

def ratePrice (θ : ℝ) := 416/99*cost θ + 6*b

private theorem at_price {o k g : ℝ} (ho : 0 < o) (ho' : o < θ) (ht : θ < 1)
    (hz : 0 ≤ z) (hz' : z < 1) (he : (1+z)/(1-z) = o⁻¹) (hk : 0 < k)
    (hh : k*(2*((∑ i ∈ range 4, z^(2*i+1) / (2*i+1)) + z^9/(1-z^2))) < 0.6931471803)
    (hg : g < 416/99*k + 6*(3684240034975648/1000000000000000)) :
    g < ratePrice θ := by
  have h := log_div_le_sum_range_add hz hz' 4
  rw [he,log_inv] at h
  have hB : -log o ≤ 2*((∑ i ∈ range 4, z^(2*i+1) / (2*i+1)) + z^9/(1-z^2)) := by
    linarith only [h]
  have he' := log_le_log ho ho'.le
  have hc : k < cost θ := by
    rw [cost,lt_div_iff₀ (neg_pos.mpr (log_neg (ho.trans ho') ht))]
    exact ((mul_le_mul_of_nonneg_left ((neg_le_neg he').trans hB) hk.le).trans_lt hh).trans
      log_two_gt_d9
  unfold ratePrice
  linarith only [hg,hc,ord_price.1]

theorem common_price (ht : 0 ≤ θ) (hu : θ < 1) (ok : SharedAt θ p₀ d₀) :
    63.9068182 < ratePrice θ := by
  apply at_price (z := 134611/3865389) (k := 9.9479241)
    (by norm_num) (shared_rate ht ok) hu <;> norm_num [sum_range_succ]

#check shared_before
#check lower_price
#check upper_price
#check shared_rate
#check common_price
#print axioms shared_before
#print axioms lower_price
#print axioms upper_price
#print axioms shared_rate
#print axioms common_price

end
end AKS701.Separated.Shared
