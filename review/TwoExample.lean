import AKS701.TwoAudit

/-!
# A local test that cannot simply drop the next-layer charge

This is a counterexample to an inequality on real parameters. It is
not a counterexample to a sorting theorem, or a claim that the tuple
is realized by some word and the shuffles chosen in the construction.
-/
namespace AKS701.Second.Example
open Law Real Law.Two
open AKS701.Law.Cert (v Q qp good log_bounds v_nn)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000

def c := I (1/2) (5/32)+27/50

private theorem enclose (i l r : ℕ) (hg : good i = true)
    (hl : l*(Q*Q) ≤ i*Law.Cert.lo i*1000000) (hr : i*Law.Cert.hi i*1000000 ≤ r*(Q*Q)) :
    (l:ℝ)/1000000 ≤ h (v i) ∧ h (v i) ≤ (r:ℝ)/1000000 := by
  have hQ := qp
  obtain ⟨h₁,h₂⟩ := log_bounds hg
  rw [h,neg_mul,neg_mul_eq_mul_neg]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (v_nn i)),
    (mul_le_mul_of_nonneg_left h₂ (v_nn i)).trans ?_⟩
  · unfold v
    rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num) (by positivity)]
    exact_mod_cast hl
  · unfold v
    rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast hr

private theorem intervals :
    0.57602 ≤ c ∧ c ≤ 0.57604 ∧ 0.64349 ≤ H (11/32) := by
  have h₀ := enclose 3169126500570573503741758013440 290046 290047
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₁ := enclose 6972078301255261708231867629568 367070 367071
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h₂ := enclose 13310331302396408715715383656448 276421 276422
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show v 3169126500570573503741758013440 = (5:ℝ)/32 by norm_num [v,Q]] at h₀
  rw [show v 6972078301255261708231867629568 = (11:ℝ)/32 by norm_num [v,Q]] at h₁
  rw [show v 13310331302396408715715383656448 = (21:ℝ)/32 by norm_num [v,Q]] at h₂
  have he : H (1/2) = log 2 := by
    rw [H,show (1:ℝ)-1/2=1/2 by norm_num,h,one_div,log_inv]; ring
  unfold c I J
  rw [he,show (1:ℝ)/2-5/32=11/32 by norm_num,
    show (1:ℝ)-(1/2+5/32)=11/32 by norm_num,
    H,show (1:ℝ)-11/32=21/32 by norm_num]
  refine ⟨?_,?_,?_⟩ <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,log_two_gt_d9,log_two_lt_d9]

private theorem symm (p : ℝ) :
    H (1-p) = H p ∧ best (1-p) (27/50) (17/128) = best p (27/50) (17/128) := by
  have he : H (1-p) = H p := by rw [H,H,sub_sub_cancel,add_comm]
  have hx : X (1-p) = X p := by rw [X,X,sub_sub_cancel,mul_comm]
  have hr : rare (1-p) = rare p := by rw [rare,rare,sub_sub_cancel,min_comm]
  exact ⟨he,by rw [best,best,W₂,W₂,A₂,A₂,base,base,Y₂,Y₂,memo,memo,T,T,hr,hx,he]⟩

private theorem value_parent : best (1/2) c (5/32) ≤ 0.4858 := by
  have hx : Two.Cert.R (X (1/2)) ≤ 0.353554 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [Two.Cert.R_four (by norm_num [X])]; norm_num [X]
  have ha : A₂ (1/2) ≤ 0.329554 := by
    unfold Two.Cert.R at hx
    rw [A₂]; linarith only [hx,show X (1/2) = 1/4 by norm_num [X]]
  have hp : valid (1/2) := by norm_num [valid]
  have he : H (1/2) = log 2 := by
    rw [H,show (1:ℝ)-1/2=1/2 by norm_num,h,one_div,log_inv]; ring
  have hb : base (1/2) (5/32)+c ≤ 0.7161 := by
    rw [base,Y₂,he,show X (1/2)=1/4 by norm_num [X]]
    calc
      _ ≤ ((203*0.6931471808-306*(1/4)+48*(1/4)^2)/500+18*(5/32)/500+0.57604:ℝ) := by
        have hlog := log_two_lt_d9.le
        have hm : memo (1/2) (5/32) ≤ 5/32 := min_le_left _ _
        have hc := intervals.2.1
        gcongr
      _ ≤ (0.7161:ℝ) := by norm_num
  apply (min_le_left _ _).trans
  rw [W₂]
  apply sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hb (A_nn hp),ha]

private theorem value_child : 0.4535 ≤ best (11/32) (27/50) (17/128) := by
  have hp : valid (11/32) := by norm_num [valid]
  have hx : 0.327328 ≤ Two.Cert.R (X (11/32)) := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (Two.Cert.R_nn hp.X_nn)
    rw [Two.Cert.R_four hp.X_nn]; norm_num [X]
  have ha : 0.305671 ≤ A₂ (11/32) := by
    unfold Two.Cert.R at hx
    rw [A₂]; linarith only [hx,show X (11/32) = 231/1024 by norm_num [X]]
  have hb : 0.67286 ≤ base (11/32) (17/128)+27/50 := by
    rw [base,Y₂,memo]; norm_num [X,min_def]
    linarith only [intervals.2.2]
  rw [best,min_eq_left (dominates hp (by norm_num) (by norm_num [rare,dy,min_def])),W₂]
  apply Real.le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_left hb (A_nn hp),ha]

/-- Both old caps, even with each child's own orientation payment, are
compatible with a value ratio above 0.9335. The new joint budget excludes
this tuple by more than 0.027. -/
theorem separation :
    let p : ℝ := 1/2
    let d : ℝ := 5/32
    let l : ℝ := 17/128
    let u : ℝ := 27/50
    Split p d ∧ Split (p-d) l ∧ Split (p+d) l ∧ 0 ≤ u ∧ 0 < c ∧
    c = I p d+(u+u)/2 ∧ c+d*log 2 ≤ H p ∧
    u+l*log 2 ≤ H (p-d) ∧ u+l*log 2 ≤ H (p+d) ∧
    H p+0.027 < c+d*log 2+charge p d l l/2 ∧
    2*(0.9335*best p c d) < best (p-d) u l + best (p+d) u l := by
  dsimp only
  have he : H (1/2) = log 2 := by
    rw [H,show (1:ℝ)-1/2=1/2 by norm_num,h,one_div,log_inv]; ring
  rw [show (1:ℝ)/2-5/32=11/32 by norm_num,
    show (1:ℝ)/2+5/32=1-11/32 by norm_num,he,(symm (11/32)).1,(symm (11/32)).2]
  refine ⟨by norm_num [Split],by norm_num [Split],by norm_num [Split],by norm_num,
    by linarith only [intervals.1],by unfold c; ring,?_,?_,?_,?_,?_⟩
  · linarith only [intervals.2.1,log_two_gt_d9]
  · linarith only [intervals.2.2,log_two_lt_d9]
  · linarith only [intervals.2.2,log_two_lt_d9]
  · norm_num [charge,price]; linarith only [intervals.1,log_two_lt_d9]
  · linarith only [value_parent,value_child]

#check separation
#print axioms separation

end
end AKS701.Second.Example
