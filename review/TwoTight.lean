import AKS701.TwoAudit

/-!
# How tight is the contraction for this specific potential?

Two explicit tests at zero noise. Both use the individual child caps
including orientation. The second test survives arbitrary changes of
the joint charge that vanish when both child spreads vanish. These
are scalar obstructions only: no network lower bound is implied.
-/
namespace AKS701.Second.Tight
open Law Law.Two Real Finset
open AKS701.Law.Cert (Q v qp good log_bounds v_nn)
open AKS701.Grouped (cost b ord_price)
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 2000

abbrev Fee := ℝ → ℝ → ℝ → ℝ → ℝ

/-- We require less than the full noisy induction, and even impose
the two extra child orientation payments. -/
def Compatible (q : Fee) (θ : ℝ) : Prop :=
  ∀ {p d l r u v c : ℝ}, Split p d → Split (p-d) l → Split (p+d) r →
    0 ≤ u → 0 ≤ v → c = I p d+(u+v)/2 →
    c+d*log 2+q p d l r/2 ≤ H p →
    u+l*log 2 ≤ H (p-d) → v+r*log 2 ≤ H (p+d) →
    best (p-d) u l + best (p+d) v r ≤ 2*(θ*best p c d)

theorem actual : Compatible charge θ₂ := by
  intro p d l r u v c hs hl hr hu hv he hp hx hy
  have hlog := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  simpa using contract_two Two.Cert.compression_test (η := 0) le_rfl hs hu hv hl.1 hr.1 he
    (by linarith only [hp]) (by linarith only [hx,mul_nonneg hl.1 hlog])
    (by linarith only [hy,mul_nonneg hr.1 hlog])

private def grid (k : ℕ) := (Q/4096)*k

private theorem ent (k l r : ℕ) (hg : good (grid k) = true)
    (hl : l*(Q*Q) ≤ grid k*Law.Cert.lo (grid k)*1000000000)
    (hr : grid k*Law.Cert.hi (grid k)*1000000000 ≤ r*(Q*Q)) :
    (l:ℝ)/1000000000 ≤ h ((k:ℝ)/4096) ∧ h ((k:ℝ)/4096) ≤ (r:ℝ)/1000000000 := by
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

variable {p d x y l r u w c a e z s t θ : ℝ} {q : Fee}

private theorem lower (hp : valid p) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : dy 720 ≤ rare p) (hh : e ≤ H p) (hm : d ≤ 16*X p/25)
    (ha : 0 ≤ a) (hpow : (a+12*X p/125)^4 ≤ X p ^ 3)
    (ht : t^2 ≤ a*((203*e-306*X p+48*(X p)^2)/500+18*d/500+c)) :
    t ≤ best p c d := by
  have ha' : a ≤ A₂ p := by
    rw [A₂,le_sub_iff_add_le]
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Two.Cert.R_nn hp.X_nn)
    change _ ≤ Two.Cert.R (X p)^4
    rw [Two.Cert.R_four hp.X_nn]; exact hpow
  rw [best,min_eq_left (dominates hp hc hx),W₂]
  apply le_sqrt_of_sq_le
  refine ht.trans (le_trans (mul_le_mul_of_nonneg_left ?_ ha)
    (mul_le_mul_of_nonneg_right ha' (add_nonneg (base_nn hp hd) hc)))
  rw [base,Y₂,memo,min_eq_left hm]; linarith only [hh]

private theorem lower_zero (hp : valid p) (hc : 0 ≤ c)
    (hx : dy 720 ≤ rare p) (hh : e ≤ H p)
    (ha : 0 ≤ a) (hpow : (a+12*X p/125)^4 ≤ X p ^ 3)
    (ht : t^2 ≤ a*((203*e-306*X p+48*(X p)^2)/500+c)) :
    t ≤ best p c 0 := by
  refine lower hp hc le_rfl hx hh (by linarith only [hp.X_nn]) ha hpow ?_
  simpa only [mul_zero,zero_div,add_zero] using ht

private theorem upper (hp : valid p) (hd : 0 ≤ d) (he : H p ≤ e)
    (ha : 0 ≤ a) (hpow : X p ^ 3 ≤ (a+12*X p/125)^4) (ht : 0 ≤ t)
    (hs : a*((203*e-306*X p+48*(X p)^2)/500+18*(16*X p/25)/500+
         (e-d*0.6931471803-z/2)) ≤ t^2)
    (hc : 0 ≤ c) (hb : c+d*log 2+z/2 ≤ H p) : best p c d ≤ t := by
  have ha' : A₂ p ≤ a := by
    have hn := hp.X_nn
    rw [A₂,sub_le_iff_le_add]
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    change Two.Cert.R (X p)^4 ≤ _
    rw [Two.Cert.R_four hp.X_nn]; exact hpow
  apply (min_le_left _ _).trans
  rw [W₂]
  apply sqrt_le_iff.mpr
  refine ⟨ht,le_trans (mul_le_mul_of_nonneg_right ha' (add_nonneg (base_nn hp hd) hc))
    ((mul_le_mul_of_nonneg_left ?_ ha).trans hs)⟩
  rw [base,Y₂]
  linarith only [he,hb,memo_le p d,mul_le_mul_of_nonneg_left log_two_gt_d9.le hd]

private theorem force_rate (ok : Compatible q θ) (hs : Split p d)
    (hx : p-d = x) (hy : p+d = y) (hl : Split x l) (hr : Split y r)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hj : u+w+q p d l r ≤ B₀ p d)
    (h₁ : u+l*log 2 ≤ H x) (h₂ : w+r*log 2 ≤ H y)
    {i j : ℝ} (v₁ : i ≤ best x u l) (v₂ : j ≤ best y w r)
    (v₀ : ∀ C, 0 ≤ C → C+d*log 2+q p d l r/2 ≤ H p → best p C d ≤ t)
    (hn : 0 ≤ s) (gap : 2*(s*t) < i+j) : s < θ := by
  let C := I p d+(u+w)/2
  have hc : 0 ≤ C := by unfold C; linarith only [hs.I_nn,hu,hw]
  have hb : C+d*log 2+q p d l r/2 ≤ H p := by
    unfold C I; unfold B₀ at hj; linarith only [hj]
  have step := ok hs (by rwa [hx] : Split (p-d) l) (by rwa [hy] : Split (p+d) r)
    hu hw (c := C) rfl hb (by rwa [hx]) (by rwa [hy])
  rw [hx,hy] at step
  have hn' : 0 ≤ best p C d := by
    have h := add_nonneg hs.valid.rare_nn hc
    exact le_min (sqrt_nonneg _) (mul_nonneg (by norm_num) (rpow_nonneg h _))
  by_contra! hf
  have ht := mul_le_mul hf (v₀ C hc hb) hn' hn
  linarith only [ht,gap,v₁,v₂,step]

private theorem charged_data :
    H (320/4096) ≤ 0.274165926 ∧ 0.129716095 ≤ H (117/4096) ∧
    0.381963224 ≤ H (523/4096) ∧ 0.449836114 ≤ B₀ (320/4096) (203/4096) := by
  have h0 := ent 320 199175403 199175407 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := ent 3776 74990511 74990519 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := ent 117 101563547 101563548 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := ent 3979 28152548 28152552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := ent 523 262800439 262800446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := ent 3573 119162785 119162797 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := ent 203 148907645 148907648 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [H,show (1:ℝ)-320/4096=3776/4096 by norm_num]; linarith only [h0.2,h1.2]
  · rw [H,show (1:ℝ)-117/4096=3979/4096 by norm_num]; linarith only [h2.1,h3.1]
  · rw [H,show (1:ℝ)-523/4096=3573/4096 by norm_num]; linarith only [h4.1,h5.1]
  · rw [B₀,J,show (320:ℝ)/4096-203/4096=117/4096 by norm_num,
      show (1:ℝ)-(320/4096+203/4096)=3573/4096 by norm_num]
    linarith only [h2.1,h6.1,h5.1,log_two_lt_d9]

theorem charged_rate (ok : Compatible charge θ) :
    0.932627 < θ := by
  let p : ℝ := 320/4096
  let d : ℝ := 203/4096
  let x : ℝ := 117/4096
  let y : ℝ := 523/4096
  let l : ℝ := 16*X x/25
  let r : ℝ := 16*X y/25
  obtain ⟨hP,hX,hY,hB⟩ := charged_data
  refine force_rate (p := p) (d := d) (x := x) (y := y) (l := l) (r := r)
    (u := 0.1066) (w := 0.3079748) (i := 0.09664900) (j := 0.26943754) (t := 0.19626632)
    ok (by norm_num [p,d,Split]) (by norm_num [p,d,x]) (by norm_num [p,d,y])
    (by norm_num [Split,x,l,X]) (by norm_num [Split,y,r,X]) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · apply le_trans _ hB; norm_num [p,d,x,y,l,r,charge,price,X]
  · apply le_trans _ hX; norm_num [l,x,X]; linarith only [log_two_lt_d9]
  · apply le_trans _ hY; norm_num [r,y,X]; linarith only [log_two_lt_d9]
  · apply lower (a := 0.065323775) (by norm_num [x,valid]) (by norm_num)
      (by norm_num [x,l,X]) (by norm_num [rare,dy,x,min_def]) hX <;> norm_num [x,l,X]
  · apply lower (a := 0.182109143) (by norm_num [y,valid]) (by norm_num)
      (by norm_num [y,r,X]) (by norm_num [rare,dy,y,min_def]) hY <;> norm_num [y,r,X]
  · intro C hc hb
    apply upper (a := 0.132112106) (by norm_num [p,valid]) (by norm_num [d]) hP
      (by norm_num) (by norm_num [p,X]) (by norm_num) _ hc hb
    norm_num [p,d,x,y,l,r,charge,price,X]

private theorem zero_data :
    H (128/4096) ≤ 0.139060804 ∧ 0.053790945 ≤ H (39/4096) ∧
    0.207193621 ≤ H (217/4096) ∧ 0.232145120 ≤ B₀ (128/4096) (89/4096) := by
  have h0 := ent 128 108304246 108304249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h1 := ent 3968 30756551 30756555 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := ent 39 44314935 44314937 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h3 := ent 4057 9476010 9476012 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h4 := ent 217 155643928 155643930 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 := ent 3879 51549693 51549699 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h6 := ent 89 83201306 83201308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · rw [H,show (1:ℝ)-128/4096=3968/4096 by norm_num]; linarith only [h0.2,h1.2]
  · rw [H,show (1:ℝ)-39/4096=4057/4096 by norm_num]; linarith only [h2.1,h3.1]
  · rw [H,show (1:ℝ)-217/4096=3879/4096 by norm_num]; linarith only [h4.1,h5.1]
  · rw [B₀,J,show (128:ℝ)/4096-89/4096=39/4096 by norm_num,
      show (1:ℝ)-(128/4096+89/4096)=3879/4096 by norm_num]
    linarith only [h2.1,h6.1,h5.1,log_two_lt_d9]

theorem zero_rate (ok : Compatible q θ) (hzero : ∀ p d, q p d 0 0 = 0) :
    0.9322569 < θ := by
  let p : ℝ := 128/4096
  let d : ℝ := 89/4096
  let x : ℝ := 39/4096
  let y : ℝ := 217/4096
  let l : ℝ := 0
  let r : ℝ := 0
  obtain ⟨hP,hX,hY,hB⟩ := zero_data
  refine force_rate (p := p) (d := d) (x := x) (y := y) (l := l) (r := r)
    (u := 0.05181) (w := 0.18033509) (i := 0.04464273) (j := 0.15387777) (t := 0.10647306)
    ok (by norm_num [p,d,Split]) (by norm_num [p,d,x]) (by norm_num [p,d,y])
    (by norm_num [Split,x,l,X]) (by norm_num [Split,y,r,X]) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) (by norm_num)
  · apply le_trans _ hB; rw [show q p d l r = 0 from hzero p d]; norm_num
  · apply le_trans _ hX; norm_num [l,x,X]
  · apply le_trans _ hY; norm_num [r,y,X]
  · apply lower_zero (a := 0.029357662) (by norm_num [x,valid]) (by norm_num)
      (by norm_num [rare,dy,x,min_def]) hX <;> norm_num [x,X]
  · apply lower_zero (a := 0.101192990) (by norm_num [y,valid]) (by norm_num)
      (by norm_num [rare,dy,y,min_def]) hY <;> norm_num [y,X]
  · intro C hc hb
    apply upper (a := 0.069670298) (by norm_num [p,valid]) (by norm_num [d]) hP
      (by norm_num) (by norm_num [p,X]) (by norm_num) _ hc hb
    rw [show q p d l r = 0 from hzero p d]; norm_num [p,d,X]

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

/-- Keep the precision multiplier, the ordering rate and the potential fixed. -/
theorem charged_price (ok : Compatible charge θ) (ht : θ < 1) :
    63.8634445 < ratePrice θ := by
  apply at_price (z := 67373/1932627) (k := 9.937602)
    (by norm_num) (charged_rate ok) ht <;> norm_num [sum_range_succ]

/-- In particular, simply raising the toll on either child spread cannot
make this analytic expression less than 63.62716. -/
theorem zero_price (ok : Compatible q θ) (hzero : ∀ p d, q p d 0 0 = 0) (ht : θ < 1) :
    63.6271635 < ratePrice θ := by
  apply at_price (z := 677431/19322569) (k := 9.88137166)
    (by norm_num) (zero_rate ok hzero) ht <;> norm_num [sum_range_succ]

theorem charged_saving (ok : Compatible charge θ) (ht : θ < 1) :
    coefficient - ratePrice θ < 0.046912 := by
  linarith only [coefficient_interval.2,charged_price ok ht]

theorem zero_saving (ok : Compatible q θ) (hzero : ∀ p d, q p d 0 0 = 0) (ht : θ < 1) :
    coefficient - ratePrice θ < 0.283193 := by
  linarith only [coefficient_interval.2,zero_price ok hzero ht]

#check actual
#check charged_rate
#check zero_rate
#check charged_price
#check zero_price
#check charged_saving
#check zero_saving
#print axioms actual
#print axioms charged_rate
#print axioms zero_rate
#print axioms charged_price
#print axioms zero_price
#print axioms charged_saving
#print axioms zero_saving

end
end AKS701.Second.Tight
