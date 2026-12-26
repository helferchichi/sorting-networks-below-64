import AKS701.TwoPotential

/-!
# Two prices for the same clipped-spread potential

Use the same joint entropy charge, the same fixed permutations and the
same sparse power as Two. The two supporting lines for the sparse term
allow exactly (1.677*1.000008+0.000493+0.187762)/2 = 0.932634208.
The interior certificate must reach that rate as well.
-/
namespace AKS701.Law
noncomputable def θ₃ : ℝ := 29144819/31250000
namespace Two.Sharp
open Real
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 9600
set_option exponentiation.threshold 2500
variable {p d C η u v l r x y z c e : ℝ}

def Score (p d l r q : ℝ) :=
  (A₂ (p-d)+A₂ (p+d))*(Y₂ (p-d)+Y₂ (p+d)+18*(l+r)/500+B₀ p d-q) ≤
    4*θ₃^2*A₂ p*(base p d+H p-d*log 2-q/2)
def TestAt (p d : ℝ) : Prop :=
  ∀ l r : ℝ, 0 ≤ l → l ≤ 16*X (p-d)/25 → 0 ≤ r → r ≤ 16*X (p+d)/25 →
    ∃ q, q ≤ charge p d l r ∧ Score p d l r q
def Test := ∀ p d : ℝ, Split p d → TestAt p d

private theorem envelope {a b r s t w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hau : a ≤ 2)
    (he : 0 ≤ η) (hw : 0 ≤ w) (hr : r ≤ 2*w) (ht : 0 ≤ t)
    (hs : t ≤ s+2*η) (hx : a*(r+s) ≤ b*(w+s/2)) :
    a*(r+t) ≤ b*(w+t/2)+4*η := by
  rcases le_total a (b/2) with h|h
  · have h₁ := mul_le_mul_of_nonneg_left hr ha
    have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*w+t by linarith)
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_right (show a-b/2 ≤ 2 by linarith) he
  linarith

private theorem cs_two {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (√(a*r)+√(b*s))^2 ≤ (a+b)*(r+s) := by
  have he : √(a*r)*√(b*s) = √(a*s)*√(b*r) := by
    rw [← sqrt_mul (by positivity),← sqrt_mul (by positivity)]
    congr 1; ring
  nlinarith [sq_nonneg (√(a*s)-√(b*r)),sq_sqrt (mul_nonneg ha hr),
    sq_sqrt (mul_nonneg hb hs),sq_sqrt (mul_nonneg ha hs),sq_sqrt (mul_nonneg hb hr)]


theorem contract (ht : Test) (he : 0 ≤ η) (hs : Split p d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hc : C = I p d+(u+v)/2)
    (hb : C+charge p d l r/2+d*log 2 ≤ H p+η) :
    W₂ (p-d) u l + W₂ (p+d) v r ≤ 2*(θ₃*W₂ p C d+√η) := by
  have hθ : 0 ≤ θ₃ := by norm_num [θ₃]
  obtain ⟨q,hq,hh⟩ := ht p d hs _ _ (memo_nn hs.low hl) (memo_le _ _)
    (memo_nn hs.high hr) (memo_le _ _)
  have hq' : q ≤ charge p d l r := hq.trans (add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (price_nn hs.valid.flip.1 hs.1))
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (price_nn hs.valid.1 hs.1)))
  have h₁ : base p d+H p-d*log 2-q/2 = base p d+I p d+(B₀ p d-q)/2 := by
    unfold I B₀; ring
  have h₂ : Y₂ (p-d)+Y₂ (p+d)+18*(memo (p-d) l+memo (p+d) r)/500+B₀ p d-q =
      base (p-d) l+base (p+d) r+(B₀ p d-q) := by unfold base; ring
  rw [Score,h₁,h₂] at hh
  have hs' : u+v ≤ B₀ p d-q+2*η := by unfold B₀; unfold I at hc; linarith only [hb,hc,hq']
  have hw := envelope (add_nonneg (A_nn hs.low) (A_nn hs.high))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ₃)) (A_nn hs.valid))
    (by linarith [A_le hs.low,A_le hs.high]) he
    (add_nonneg (base_nn hs.valid hs.1) hs.I_nn)
    (base_sum hs l r) (add_nonneg hu hv) hs' hh
  have hcs := cs_two (A_nn hs.low) (A_nn hs.high) (add_nonneg (base_nn hs.low hl) hu)
    (add_nonneg (base_nn hs.high hr) hv)
  rw [show base (p-d) l+u+(base (p+d) r+v) = base (p-d) l+base (p+d) r+(u+v) by ring] at hcs
  rw [show base p d+I p d+(u+v)/2 = base p d+C by linarith] at hw
  have hc' : 0 ≤ C := by linarith [hs.I_nn]
  have hsq : W₂ p C d ^2 = A₂ p*(base p d+C) :=
    sq_sqrt (mul_nonneg (A_nn hs.valid) (add_nonneg (base_nn hs.valid hs.1) hc'))
  have hx : 0 ≤ W₂ p C d := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  apply (hcs.trans hw).trans
  rw [show 4*θ₃^2*A₂ p*(base p d+C) = 4*θ₃^2*(A₂ p*(base p d+C)) by ring,← hsq]
  nlinarith only [sq_sqrt he,mul_nonneg (mul_nonneg hθ hx) (sqrt_nonneg η)]

private theorem support (hx : 0 ≤ x) (hc : 0 ≤ c) (he : 0 ≤ e)
    (hk : 89^89*10^10 ≤ 99^99*c^89*e^10) : x^β ≤ c*x+e := by
  have h₁ : 0 ≤ 99*c*x/89 := by positivity
  have h₂ : 0 ≤ 99*e/10 := by positivity
  have hh := geom_mean_le_arith_mean2_weighted
    (by norm_num : (0:ℝ) ≤ 89/99) (by norm_num : (0:ℝ) ≤ 10/99) h₁ h₂ (by norm_num)
  apply le_trans _ (hh.trans_eq (by ring :
    89/99*(99*c*x/89)+10/99*(99*e/10) = c*x+e))
  apply le_of_pow_le_pow_left₀ (by decide : (99:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast hx, β, mul_pow,← rpow_mul_natCast h₁,← rpow_mul_natCast h₂,
    show (89:ℝ)/99*↑(99:ℕ) = ↑(89:ℕ) by norm_num,
    show (10:ℝ)/99*↑(99:ℕ) = ↑(10:ℕ) by norm_num,rpow_natCast,rpow_natCast,rpow_natCast]
  linarith only [mul_le_mul_of_nonneg_right hk (pow_nonneg hx 89)]

theorem two_powers (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0.975*x+0.5*y ≤ 1.000008*z) :
    x^β+y^β ≤ 2*θ₃*z^β := by
  have hβ : 0 < β := by norm_num [β]
  rcases hz.eq_or_lt with h₀|h₀
  · have he : x = 0 := by linarith
    have hf : y = 0 := by linarith
    simp [he,hf,← h₀,zero_rpow hβ.ne']
  have hm : 0.975*(x/z)+0.5*(y/z) ≤ 1.000008 := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ h₀]
    exact h
  have h₁ := support (c := 1.635075) (e := 0.000493) (div_nonneg hx hz)
    (by norm_num) (by norm_num) (by norm_num)
  have h₂ := support (c := 0.8385) (e := 0.187762) (div_nonneg hy hz)
    (by norm_num) (by norm_num) (by norm_num)
  have hw : (x/z)^β+(y/z)^β ≤ 2*θ₃ := by unfold θ₃; linarith only [h₁,h₂,hm]
  rw [div_rpow hx hz,div_rpow hy hz,← add_div,div_le_iff₀ (rpow_pos_of_pos h₀ _)] at hw
  exact hw

private theorem region (hp : valid p) (hc : 0 ≤ C) (hh : ¬ W₂ p C d ≤ T p C) :
    rare p ≤ dy 720 :=
  le_of_not_ge (fun hr => hh (dominates hp hc hr))

private theorem scarce (he : 0 ≤ η) (hs : Split p d) (hr : rare p ≤ dy 720)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hu' : u ≤ H (p-d)+η) (hv' : v ≤ H (p+d)+η) :
    best (p-d) u l + best (p+d) v r ≤ 2*(θ₃*T p C+√η) := by
  have hC : 0 ≤ C := by linarith [hs.I_nn]
  have hz : 0 ≤ rare p+C := add_nonneg hs.valid.rare_nn hC
  have hθ : 0 ≤ θ₃ := by norm_num [θ₃]
  have hs' : rare (p-d)+rare (p+d) ≤ 2*rare p := by
    unfold rare
    apply le_trans _ (show min (2*p) (2*(1-p)) ≤ 2*min p (1-p) by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)])
    exact le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by linarith))
      ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by linarith))
  rcases le_total η (dy 92) with ht|ht
  · have h₁ := add_nonneg hs.low.rare_nn hu
    have h₂ := add_nonneg hs.high.rare_nn hv
    have h₃ := add_nonneg hz he
    have hw : (rare (p-d)+u)^β+(rare (p+d)+v)^β ≤ 2*θ₃*(rare p+C+η)^β := by
      rcases min_le_iff.mp hr with hr|hr
      · exact two_powers h₁ h₂ h₃ (Child.asymmetric hs hr he hu hv hc hu')
      have hf : Split (1-p) d := ⟨hs.1,hs.2.2,by linarith [hs.2.1]⟩
      have hI : I (1-p) d = I p d := by
        rw [I,I,J,J,H,H,sub_sub_cancel,show 1-p-d=1-(p+d) by ring,
          show 1-(1-p+d)=p-d by ring]; ring
      have hm (x : ℝ) : rare (1-x) = rare x := by rw [rare,rare,sub_sub_cancel,min_comm]
      have ha := Child.asymmetric hf hr he hv hu (C := C) (by rw [hI,add_comm v];exact hc)
        (by rw [show 1-p-d=1-(p+d) by ring,H_eq,binEntropy_one_sub]; rw [H_eq] at hv'; exact hv')
      rw [show 1-p-d=1-(p+d) by ring,show 1-p+d=1-(p-d) by ring,hm,hm,hm] at ha
      rw [add_comm (_^β)]; exact two_powers h₂ h₁ h₃ ha
    apply (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    unfold T
    have h₄ := mul_le_mul_of_nonneg_left (add_noise hz he ht) hθ
    have h₅ := mul_le_of_le_one_left (sqrt_nonneg η) (by norm_num [θ₃] : θ₃ ≤ 1)
    linarith only [hw,h₄,h₅]
  · have h₁ := coarse (d := l) hs.low (by linarith [hs.high.rare_nn]) ht hu'
    have h₂ := coarse (d := r) hs.high (by linarith [hs.low.rare_nn]) ht hv'
    have h₃ : 0 ≤ θ₃*T p C := mul_nonneg hθ (mul_nonneg (by norm_num) (rpow_nonneg hz _))
    linarith only [h₁,h₂,h₃]


theorem contract_two (ht : Test) : Closure θ₃ := by
  intro η p d u v C l r he hs hu hv hl hr hc hb hu' hv'
  by_cases h : W₂ p C d ≤ T p C
  · rw [show best p C d = W₂ p C d from min_eq_left h]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans
      (contract ht he hs hu hv hl hr hc hb)
  have hreg := region hs.valid (by linarith [hs.I_nn]) h
  rw [show best p C d = T p C from min_eq_right (le_of_not_ge h)]
  exact scarce he hs hreg hu hv hc hu' hv'
end
end Two.Sharp
end AKS701.Law
