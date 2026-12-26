import AKS701.TwoCharge
import AKS701.TwoMass

/-! Two-component potential. The branch and all the extra state used
here are for analysis only: each network is selected before its input. -/
namespace AKS701.Law.Two
open Real
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 9600
set_option exponentiation.threshold 1600
variable {p d u v C η θ l r : ℝ}

theorem best_lo (hp : valid p) : rare p ≤ 8*best p 0 0 := by
  unfold best
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  refine le_min (W_lo hp) ?_
  have h₁ : rare p ≤ (rare p)^β := by
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ 89/99) (by norm_num [β] : β ≤ 1)
  rw [T,add_zero]; linarith [hp.rare_nn]

theorem best_bound (hp : valid p) : best p (H p) 0 ≤ 2*√(rare p) :=
  (min_le_left _ _).trans (W_hi hp)

private theorem region (hp : valid p) (hc : 0 ≤ C) (hh : ¬ W₂ p C d ≤ T p C) :
    rare p ≤ dy 720 :=
  le_of_not_ge (fun hr => hh (dominates hp hc hr))

theorem best_noise (hp : valid p) (he : 0 ≤ η) (hc₀ : 0 ≤ C) (hd : 0 ≤ d)
    (hcap : C+18*memo p d/500 ≤ H p+η) :
    best p C d ≤ best p (H p) 0+√η := by
  have hc : C ≤ H p+η := by linarith [memo_nn hp hd]
  by_cases h : W₂ p (H p) 0 ≤ T p (H p)
  · rw [show best p (H p) 0 = W₂ p (H p) 0 from min_eq_left h]
    exact (min_le_left _ _).trans (W_noise hp he hcap)
  have hH := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hr := region hp hH h
  rw [show best p (H p) 0 = T p (H p) from min_eq_right (le_of_not_ge h)]
  rcases le_total η (dy 92) with ht|ht
  · apply (min_le_right _ _).trans
    apply le_trans _ (add_noise (add_nonneg hp.rare_nn hH) he ht)
    unfold T
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (add_nonneg hp.rare_nn hc₀)
      (by linarith) (by norm_num [β])) (by norm_num)
  have ht' : 0 ≤ T p (H p) :=
    mul_nonneg (by norm_num) (rpow_nonneg (add_nonneg hp.rare_nn hH) _)
  exact (coarse (d := d) hp (by linarith [hp.rare_nn]) ht hc).trans (le_add_of_nonneg_left ht')

private theorem scarce (he : 0 ≤ η) (hs : Split p d) (hr : rare p ≤ dy 720)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hu' : u ≤ H (p-d)+η) (hv' : v ≤ H (p+d)+η) :
    best (p-d) u l + best (p+d) v r ≤ 2*(θ₂*T p C+√η) := by
  have hC : 0 ≤ C := by linarith [hs.I_nn]
  have hz : 0 ≤ rare p+C := add_nonneg hs.valid.rare_nn hC
  have hθ : 0 ≤ θ₂ := by norm_num [θ₂]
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
    have hw : (rare (p-d)+u)^β+(rare (p+d)+v)^β ≤ 2*θ₂*(rare p+C+η)^β := by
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
    have h₅ := mul_le_of_le_one_left (sqrt_nonneg η) (by norm_num [θ₂] : θ₂ ≤ 1)
    linarith only [hw,h₄,h₅]
  · have h₁ := coarse (d := l) hs.low (by linarith [hs.high.rare_nn]) ht hu'
    have h₂ := coarse (d := r) hs.high (by linarith [hs.low.rare_nn]) ht hv'
    have h₃ : 0 ≤ θ₂*T p C := mul_nonneg hθ (mul_nonneg (by norm_num) (rpow_nonneg hz _))
    linarith only [h₁,h₂,h₃]


def Closure (θ : ℝ) : Prop :=
  ∀ {η p d u v C l r : ℝ}, 0 ≤ η → Split p d → 0 ≤ u → 0 ≤ v → 0 ≤ l → 0 ≤ r →
    C = I p d+(u+v)/2 → C+charge p d l r/2+d*log 2 ≤ H p+η →
    u ≤ H (p-d)+η → v ≤ H (p+d)+η →
    best (p-d) u l + best (p+d) v r ≤ 2*(θ*best p C d+√η)

theorem contract_two (ht : Test) : Closure θ₂ := by
  intro η p d u v C l r he hs hu hv hl hr hc hb hu' hv'
  by_cases h : W₂ p C d ≤ T p C
  · rw [show best p C d = W₂ p C d from min_eq_left h]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans
      (contract ht he hs hu hv hl hr hc hb)
  have hreg := region hs.valid (by linarith [hs.I_nn]) h
  rw [show best p C d = T p C from min_eq_right (le_of_not_ge h)]
  exact scarce he hs hreg hu hv hc hu' hv'
end
end AKS701.Law.Two

/-! The same proof-visible spread is used for the entropy selection
and for the radius invariant. -/
namespace AKS701.Law.Two
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {a w : ℕ} {R η θ : ℝ}
variable {E : Bits A → ℝ} {bad : Bool → Bits A → Finset A}

structure Packed (a : ℕ) (R θ η : ℝ) (C E : Bits A → ℝ) (bad : Bool → Bits A → Finset A)
    (f : Bits A → Bits A) (s : Finset (Bits A)) : Prop where
  net : Net a f
  mass : Reserve C R η
  swaps : Swaps C E bad
  lo : ∀ x, 0 ≤ C x
  hi : ∀ x, C x + 18*memo (dens x) (E x)/500 ≤ H (dens x) + η
  count : #s ≤ 2^(2^a)
  cover : ∀ x, ∃ z ∈ s, CloseCount x z ∧ ham (f x) z ≤
    N A*radius a θ η (best (dens x) (C x) (E x))

theorem Packed.cap {C : Bits A → ℝ} {f : Bits A → Bits A} {s : Finset (Bits A)}
    (h : Packed a R θ η C E bad f s) (x : Bits A) :
    C x ≤ H (dens x)+η := by
  linarith only [h.hi x,memo_nn (dens_valid x) (h.swaps.nonneg x)]

theorem seed (hn : N A ≤ R) (he : 0 ≤ η) (h : 8*log (R+1) ≤ N A*η) (θ : ℝ) :
    Packed 0 R θ η (fun _ : Bits A => 0) (fun _ => 0) (fun _ _ => ∅)
      id {fun _ => false,fun _ => true} := by
  refine ⟨Net.identity _ _,initial hn h,leaf_swaps,fun _ => le_rfl,?_,?_,?_⟩
  · intro x
    linarith only [show memo (dens x) 0 ≤ 0 from min_le_left _ _,
      (dens_valid x).H_lower,(dens_valid x).X_nn,he]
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
    (h : Packed a R θ η C E bad f s) (ht : Closure θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16)
    (he : 0 ≤ η) (hn : N A ≤ R) :
    ∃ C' E' bad' f' s', Packed (A := Bool × A) (a+1) R θ η C' E' bad' f' s' := by
  obtain ⟨u,v,hb,hval⟩ := h.swaps.choose hn h.mass
  let f' (x : Duo A) := join (f (Law.lo x ∘ u)) (f (Law.hi x ∘ v))
  refine ⟨branch C u v,spread,flags,f',(s ×ˢ s).image (fun t => join t.1 t.2),
    ?_,hb,branch_swaps C u v,?_,?_,?_,?_⟩
  · rw [add_comm]
    exact (Net.compare A).seq ((h.net.pre u).parallel (h.net.pre v))
  · intro x; unfold branch
    exact add_nonneg (split_ok x).I_nn (div_nonneg (add_nonneg (h.lo _) (h.lo _)) (by norm_num))
  · intro x
    have hv := hval x
    unfold lifted at hv
    have hc := charge_nn (split_ok x) (h.swaps.nonneg (Law.lo x ∘ u))
      (h.swaps.nonneg (Law.hi x ∘ v))
    have hl : 18/500 ≤ log 2 := by linarith [log_two_gt_d9]
    linarith only [hc,hv,mul_le_mul_of_nonneg_left hl (split_ok x).1,
      show memo (dens x) (spread x) ≤ spread x from min_le_left _ _]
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
    have hlu : C (Law.lo x ∘ u) ≤ H (dens x-spread x)+η := by
      have hh := h.cap (Law.lo x ∘ u)
      rwa [dens_map,(side_dens x).1] at hh
    have hlv : C (Law.hi x ∘ v) ≤ H (dens x+spread x)+η := by
      have hh := h.cap (Law.hi x ∘ v)
      rwa [dens_map,(side_dens x).2] at hh

    have hc := ht he (split_ok x) (h.lo (Law.lo x ∘ u)) (h.lo (Law.hi x ∘ v))
      (h.swaps.nonneg (Law.lo x ∘ u)) (h.swaps.nonneg (Law.hi x ∘ v))
      (C := branch C u v x) rfl (hval x) hlu hlv
    have ha := mul_le_mul_of_nonneg_left (radius_step (a := a) hθ hu hc) (Nnonneg A)
    dsimp only [f']; rw [ham_join,Ntwo]; linarith

theorem packed (ht : Closure θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16) (he : 0 ≤ η)
    (hw : 0 < w) (hn : (↑(2^a*w:ℕ):ℝ) ≤ R) (h : 8*log (R+1) ≤ w*η) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
      Fintype.card A = 2^a*w ∧ ∃ C E bad f s, Packed (A := A) a R θ η C E bad f s := by
  induction a with
  | zero =>
    letI : NeZero w := ⟨hw.ne'⟩
    rw [pow_zero,one_mul] at hn
    refine ⟨Fin w,inferInstance,inferInstance,inferInstance,by simp,_,_,_,_,_,seed ?_ he ?_ θ⟩
    · simpa [N] using hn
    · simpa [N] using h
  | succ a ih =>
    have hm : (↑(2^a*w:ℕ):ℝ) ≤ R := by
      apply le_trans _ hn; exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ a))
    obtain ⟨A,t,e,r,hA,C,E,bad,f,s,hp⟩ := ih hm
    have hl : N A ≤ R := by rw [N,hA]; exact hm
    refine ⟨Bool × A,inferInstance,inferInstance,inferInstance,?_,hp.next ht hθ hu he hl⟩
    rw [Fintype.card_prod,Fintype.card_bool,hA,pow_succ]; ring


end
end AKS701.Law.Two
