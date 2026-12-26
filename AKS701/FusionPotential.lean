import AKS701.FusionEdge
import AKS701.Pulse.Sparse

/-!
# The minimum is another compression potential

The choice is local to the analysis, not to the comparison gates.
Both children can always be charged at the potential selected by the
parent. The sparse estimate needs no assertions about dense splits.
-/
namespace AKS701.Law.Fusion
open Real
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
variable {p d u v C η θ : ℝ}

private theorem rare_sum (_hs : Split p d) : rare (p-d)+rare (p+d) ≤ 2*rare p := by
  unfold rare
  rcases le_total p (1-p) with hp|hp
  · rw [min_eq_left hp]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by linarith)
  · rw [min_eq_right hp]
    exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by linarith)

theorem best_lo (hp : valid p) : rare p ≤ 8*best p 0 := by
  have h₁ : rare p ≤ R (rare p) := by
    unfold R
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ 79/100) (by norm_num : (79:ℝ)/100 ≤ 1)
  have h₂ : rare p ≤ A p := by unfold A; linarith [hp.rare_nn]
  have h₃ : rare p ≤ S p 0 := by
    apply le_sqrt_of_sq_le
    rw [sq,add_zero]; exact mul_le_mul_of_nonneg_right h₂ hp.rare_nn
  rw [best,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  exact le_min hp.W_lo (by linarith [hp.rare_nn])

private theorem small_A (hp : valid p) (hr : rare p ≤ 2*dy 256) : A p ≤ 1 := by
  have h₁ : R (rare p) ≤ √(rare p) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le (by norm_num) (by norm_num)
  have h₂ : √(rare p) ≤ 1/1024 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hr.trans (by norm_num [dy])⟩
  unfold A; linarith

/-- Outside the sparse region the interior potential wins, for every
nonnegative cost. This also covers crossing the interface at a child. -/
theorem dominates (hp : valid p) (hc : 0 ≤ C) (hr : dy 256 ≤ rare p) : W p C ≤ S p C := by
  have hr' := lt_of_lt_of_le (dy_pos _) hr
  have h₁ : 1/16 ≤ (rare p)^((11:ℝ)/900) := by
    apply le_of_pow_le_pow_left₀ (by decide : (64:ℕ) ≠ 0) (rpow_nonneg hp.rare_nn _)
    rw [← rpow_mul_natCast hp.rare_nn]
    apply le_trans (show ((1:ℝ)/16)^64 ≤ dy 256 by norm_num [dy])
    apply hr.trans
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ (11:ℝ)/900*↑(64:ℕ))
      (by norm_num : (11:ℝ)/900*↑(64:ℕ) ≤ 1)
  have h₂ : A₀ p ≤ 16*R (rare p) := by
    refine (hp.A_upper.trans (rpow_le_rpow hp.X_nn hp.X_rare (by norm_num))).trans ?_
    rw [R,show (79:ℝ)/100 = 7/9+11/900 by norm_num,rpow_add hr']
    linarith only [mul_le_mul_of_nonneg_left h₁
      (rpow_nonneg hp.rare_nn ((7:ℝ)/9))]
  have hl : -log (rare p) ≤ 180 := by
    have hh := log_le_log (dy_pos _) hr
    rw [dy,log_div one_ne_zero (by positivity),log_one,log_pow] at hh
    push_cast at hh; linarith [log_two_lt_d9]
  have he : H p = H (rare p) := by
    unfold rare
    rcases le_total p (1-p) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,H_eq,binEntropy_one_sub]
  have h₃ : H p ≤ 181*rare p := by
    have hh := tangent hp.rare_valid.flip.1 (show (0:ℝ) < 1 by norm_num)
    rw [log_one] at hh
    rw [he,H]
    change -(rare p)*log (rare p)+h (1-rare p) ≤ _
    linarith only [hh,mul_le_mul_of_nonneg_left hl hp.rare_nn]
  have h₄ : Y p+C ≤ 64*(rare p+C) := by
    unfold Y
    linarith only [h₃,hc,hp.rare_nn,hp.X_nn,
      mul_le_mul_of_nonneg_left hp.X_le hp.X_nn,sq (X p)]
  apply sqrt_le_sqrt
  have hh := mul_le_mul h₂ h₄ (add_nonneg hp.Y_nn hc)
    (mul_nonneg (by norm_num) (R_nn hp.rare_nn))
  unfold A; linarith only [hh]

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


private theorem sparse_contract (he : 0 ≤ η) (hs : Split p d)
    (hr : rare p ≤ dy 256) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hc : C = I p d+(u+v)/2) (hb : C+d*log 2 ≤ H p+η) :
    S (p-d) u + S (p+d) v ≤ 2*(θ₀*S p C+√η) := by
  have hh := edge hs hr
  have heq : rare p+H p-d*log 2 = rare p+I p d+B₀ p d/2 := by unfold I B₀; ring
  rw [heq] at hh
  have hs' : u+v ≤ B₀ p d+2*η := by unfold B₀; unfold I at hc; linarith
  have h₁ := small_A hs.low (by linarith [rare_sum hs,hs.high.rare_nn])
  have h₂ := small_A hs.high (by linarith [rare_sum hs,hs.low.rare_nn])
  have hw := envelope (add_nonneg (A_nn hs.low) (A_nn hs.high))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg θ₀)) (A_nn hs.valid))
    (by linarith) he (add_nonneg hs.valid.rare_nn hs.I_nn)
    (by linarith [rare_sum hs,hs.I_nn]) (add_nonneg hu hv) hs' hh
  have hcs := cs_two (A_nn hs.low) (A_nn hs.high) (add_nonneg hs.low.rare_nn hu)
    (add_nonneg hs.high.rare_nn hv)
  rw [show rare (p-d)+u+(rare (p+d)+v) = rare (p-d)+rare (p+d)+(u+v) by ring] at hcs
  rw [show rare p+I p d+(u+v)/2 = rare p+C by linarith] at hw
  have hc' : 0 ≤ C := by linarith [hs.I_nn]
  have hsq : S p C ^2 = A p*(rare p+C) :=
    sq_sqrt (mul_nonneg (A_nn hs.valid) (add_nonneg hs.valid.rare_nn hc'))
  have hx : 0 ≤ S p C := sqrt_nonneg _
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  apply le_of_sq_le_sq _ (by positivity)
  apply (hcs.trans hw).trans
  rw [show 4*θ₀^2*A p*(rare p+C) = 4*θ₀^2*(A p*(rare p+C)) by ring,← hsq]
  nlinarith [sq_sqrt he,mul_nonneg (mul_nonneg hθ hx) (sqrt_nonneg η)]

def Closure (θ : ℝ) : Prop :=
  ∀ {η p d u v C : ℝ}, 0 ≤ η → Split p d → 0 ≤ u → 0 ≤ v →
    C = I p d+(u+v)/2 → C+d*log 2 ≤ H p+η →
    best (p-d) u + best (p+d) v ≤ 2*(θ*best p C+√η)

theorem contract_both (ht : CompressionTest θ₀) : Closure θ₀ := by
  intro η p d u v C he hs hu hv hc hb
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hw : best (p-d) u + best (p+d) v ≤ 2*(θ₀*W p C+√η) :=
    (add_le_add (min_le_left _ _) (min_le_left _ _)).trans
      (contract ht hθ he hs hu hv hc hb)
  by_cases h : W p C ≤ S p C
  · rw [show best p C = W p C from min_eq_left h]; exact hw
  have hr : rare p ≤ dy 256 := le_of_not_ge
    (fun hh => h (dominates hs.valid (by linarith [hs.I_nn]) hh))
  rw [show best p C = S p C from min_eq_right (le_of_not_ge h)]
  exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    (sparse_contract he hs hr hu hv hc hb)

/-- Noise is still paid only once per step. No factor of 32 is charged to it. -/
theorem best_noise (hp : valid p) (he : 0 ≤ η) (hc : C ≤ H p+η) :
    best p C ≤ best p (H p)+√η := by
  by_cases h : W p (H p) ≤ S p (H p)
  · rw [show best p (H p) = W p (H p) from min_eq_left h]
    exact (min_le_left _ _).trans (Pulse.W_noise hp he hc)
  have hH := hp.rare_X.trans hp.H_lower
  have hr : rare p ≤ dy 256 :=
    le_of_not_ge (fun hh => h (dominates hp (hp.rare_nn.trans hH) hh))
  have hA := small_A hp (by linarith [hp.rare_nn])
  rw [show best p (H p) = S p (H p) from min_eq_right (le_of_not_ge h)]
  apply (min_le_right _ _).trans
  have hn : 0 ≤ A p*(rare p+H p) :=
    mul_nonneg (A_nn hp) (add_nonneg hp.rare_nn (hp.rare_nn.trans hH))
  unfold S
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hc (A_nn hp),mul_le_mul_of_nonneg_right hA he,
    sq_sqrt hn,sq_sqrt he,mul_nonneg (sqrt_nonneg (A p*(rare p+H p))) (sqrt_nonneg η)]

theorem best_bound (hp : valid p) : best p (H p) ≤ 2*√(rare p) := by
  apply (min_le_left _ _).trans
  simpa using hp.W_hi (le_refl 0) (by rw [add_zero] : H p ≤ H p+0)

end
end AKS701.Law.Fusion

/-! Repeat the packet induction with the new potential. All wiring, mass,
radius and close-count definitions are the original ones from LawCompress. -/
namespace AKS701.Law.Fusion
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {a w : ℕ} {R η θ : ℝ}

structure Packed (a : ℕ) (R θ η : ℝ) (C : Bits A → ℝ) (f : Bits A → Bits A)
    (s : Finset (Bits A)) : Prop where
  net : Net a f
  mass : Budget C R η
  lo : ∀ x, 0 ≤ C x
  hi : ∀ x, C x ≤ H (dens x) + η
  count : #s ≤ 2^(2^a)
  cover : ∀ x, ∃ z ∈ s, CloseCount x z ∧ ham (f x) z ≤ N A*radius a θ η (best (dens x) (C x))

theorem seed (hn : N A ≤ R) (he : 0 ≤ η) (h : 5*log (R+1) ≤ N A*η) (θ : ℝ) :
    Packed 0 R θ η (fun _ : Bits A => 0) id {fun _ => false,fun _ => true} := by
  refine ⟨Net.identity _ _,leaf_budget hn h,fun _ => le_rfl,?_,?_,?_⟩
  · intro x; linarith [(dens_valid x).H_lower,(dens_valid x).X_nn]
  · exact (card_insert_le _ _).trans (by simp)
  intro x
  have ht := mul_le_mul_of_nonneg_left (best_lo (dens_valid x)) (Nnonneg A)
  rw [rare,mul_min_of_nonneg _ _ (Nnonneg A),mul_sub,mul_one,dens_eq] at ht
  have hle : (num x:ℝ) ≤ N A := by unfold N; exact_mod_cast num_le x
  have h₀ : (num (fun _ : A => false):ℝ) = 0 := by simp [num_sum]
  have h₁ : (num (fun _ : A => true):ℝ) = N A := by simp [num_sum,N]
  rcases le_total (num x:ℝ) (N A-num x) with hx|hx
  · refine ⟨fun _ => false,by simp,⟨by rw [h₀]; positivity,by rw [h₀]; linarith⟩,?_⟩
    rw [min_eq_left hx] at ht
    rw [ham_comm,ham_mono (show (fun _ => false) ≤ id x by intro i; simp),h₀]
    simp only [radius,pow_zero,mul_one,sub_self,mul_zero,zero_mul,add_zero,id_eq]; linarith
  · refine ⟨fun _ => true,by simp,⟨by rw [h₁]; linarith,by rw [h₁]; linarith⟩,?_⟩
    rw [min_eq_right hx] at ht
    rw [ham_mono (show id x ≤ (fun _ => true) by intro i; simp),h₁]
    simp only [radius,pow_zero,mul_one,sub_self,mul_zero,zero_mul,add_zero,id_eq]; linarith

theorem Packed.next {C : Bits A → ℝ} {f : Bits A → Bits A} {s : Finset (Bits A)}
    (h : Packed a R θ η C f s) (ht : Closure θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16)
    (he : 0 ≤ η) (hn : N A ≤ R) :
    ∃ (C' : Duo A → ℝ) (f' : Duo A → Duo A) (s' : Finset (Duo A)), Packed (a+1) R θ η C' f' s' := by
  obtain ⟨u,v,hb⟩ := next_budget C hn h.mass
  let f' (x : Duo A) := join (f (Law.lo x ∘ u)) (f (Law.hi x ∘ v))
  have hr : 0 ≤ R := (Nnonneg A).trans hn
  refine ⟨branch C u v,f',(s ×ˢ s).image (fun t => join t.1 t.2),?_,hb,?_,?_,?_,?_⟩
  · rw [add_comm]
    exact (Net.compare A).seq ((h.net.pre u).parallel (h.net.pre v))
  · intro x; unfold branch
    exact add_nonneg (split_ok x).I_nn (div_nonneg (add_nonneg (h.lo _) (h.lo _)) (by norm_num))
  · intro x
    apply le_trans _ (entropy_budget hr hb x)
    exact le_add_of_nonneg_right (mul_nonneg (split_ok x).1 (log_nonneg (by norm_num)))
  · apply card_image_le.trans
    rw [card_product,pow_succ (2:ℕ) a,pow_mul,sq]
    exact Nat.mul_le_mul h.count h.count
  intro x
  obtain ⟨z,hz,hz',hd⟩ := h.cover (Law.lo x ∘ u)
  obtain ⟨y,hy,hy',hd'⟩ := h.cover (Law.hi x ∘ v)
  refine ⟨join z y,mem_image.mpr ⟨(z,y),mem_product.mpr ⟨hz,hy⟩,rfl⟩,?_,?_⟩
  · unfold CloseCount at *
    rw [num_map] at hz' hy'
    rw [num_join,side_count,Ntwo]
    constructor <;> linarith [hz'.1,hz'.2,hy'.1,hy'.2]
  · rw [dens_map,(side_dens x).1] at hd
    rw [dens_map,(side_dens x).2] at hd'
    have hc := ht he (split_ok x) (h.lo (Law.lo x ∘ u)) (h.lo (Law.hi x ∘ v))
      (C := branch C u v x) rfl (entropy_budget hr hb x)
    have ha := mul_le_mul_of_nonneg_left (radius_step (a := a) hθ hu hc) (Nnonneg A)
    dsimp only [f']; rw [ham_join,Ntwo]; linarith

theorem packed (ht : Closure θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16) (he : 0 ≤ η)
    (hw : 0 < w) (hn : (↑(2^a*w:ℕ):ℝ) ≤ R) (h : 5*log (R+1) ≤ w*η) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
      Fintype.card A = 2^a*w ∧ ∃ C f s, Packed (A := A) a R θ η C f s := by
  induction a with
  | zero =>
    letI : NeZero w := ⟨hw.ne'⟩
    rw [pow_zero,one_mul] at hn
    refine ⟨Fin w,inferInstance,inferInstance,inferInstance,by simp,_,_,_,seed ?_ he ?_ θ⟩
    · simpa [N] using hn
    · simpa [N] using h
  | succ a ih =>
    have hm : (↑(2^a*w:ℕ):ℝ) ≤ R := by
      apply le_trans _ hn; exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ a))
    obtain ⟨A,t,e,r,hA,C,f,s,hp⟩ := ih hm
    have hl : N A ≤ R := by rw [N,hA]; exact hm
    refine ⟨Bool × A,inferInstance,inferInstance,inferInstance,?_,hp.next ht hθ hu he hl⟩
    rw [Fintype.card_prod,Fintype.card_bool,hA,pow_succ]; ring


end
end AKS701.Law.Fusion
