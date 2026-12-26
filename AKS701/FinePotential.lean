import AKS701.FineCharge

/-!
# Four compression bounds on one fixed comparison tree

In the new branch the lower child pays a larger share when the parent
has very few ones. Exchange the children when zeros are rare. Neither
choice is made by the circuit.
-/
namespace AKS701.Law.Fine
open Real
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 9600
set_option exponentiation.threshold 1600
variable {p d u v C η θ : ℝ}

theorem best_lo (hp : valid p) : rare p ≤ 8*best p 0 := by
  unfold best
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  refine le_min (Child.best_lo hp) ?_
  have h₁ : rare p ≤ (rare p)^β := by
    simpa using rpow_le_rpow_of_exponent_ge' hp.rare_nn hp.rare_le
      (by norm_num : (0:ℝ) ≤ 193/214) (by norm_num [β] : β ≤ 1)
  rw [T,add_zero]; linarith [hp.rare_nn]

theorem best_bound (hp : valid p) : best p (H p) ≤ 2*√(rare p) :=
  (min_le_left _ _).trans (Child.best_bound hp)

private theorem region (hp : valid p) (hc : 0 ≤ C) (hh : ¬ Child.best p C ≤ T p C) :
    rare p ≤ dy 119840 :=
  le_of_not_ge (fun hr => hh ((min_le_right _ _).trans (dominates hp hc hr)))

theorem best_noise (hp : valid p) (he : 0 ≤ η) (hc₀ : 0 ≤ C) (hc : C ≤ H p+η) :
    best p C ≤ best p (H p)+√η := by
  by_cases h : Child.best p (H p) ≤ T p (H p)
  · rw [show best p (H p) = Child.best p (H p) from min_eq_left h]
    exact (min_le_left _ _).trans (Child.best_noise hp he hc₀ hc)
  have hH := hp.rare_nn.trans (hp.rare_X.trans hp.H_lower)
  have hr := region hp hH h
  rw [show best p (H p) = T p (H p) from min_eq_right (le_of_not_ge h)]
  rcases le_total η (dy 80) with ht|ht
  · apply (min_le_right _ _).trans
    apply le_trans _ (add_noise (add_nonneg hp.rare_nn hH) he ht)
    unfold T
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (add_nonneg hp.rare_nn hc₀)
      (by linarith) (by norm_num [β])) (by norm_num)
  have ht' : 0 ≤ T p (H p) :=
    mul_nonneg (by norm_num) (rpow_nonneg (add_nonneg hp.rare_nn hH) _)
  exact (coarse hp (by linarith [hp.rare_nn]) ht hc).trans (le_add_of_nonneg_left ht')

private theorem scarce (he : 0 ≤ η) (hs : Split p d) (hr : rare p ≤ dy 119840)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : C = I p d+(u+v)/2)
    (hu' : u ≤ H (p-d)+η) (hv' : v ≤ H (p+d)+η) :
    best (p-d) u + best (p+d) v ≤ 2*(θ₀*T p C+√η) := by
  have hC : 0 ≤ C := by linarith [hs.I_nn]
  have hz : 0 ≤ rare p+C := add_nonneg hs.valid.rare_nn hC
  have hθ : 0 ≤ θ₀ := by norm_num [θ₀]
  have hs' : rare (p-d)+rare (p+d) ≤ 2*rare p := by
    unfold rare
    apply le_trans _ (show min (2*p) (2*(1-p)) ≤ 2*min p (1-p) by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)])
    exact le_min ((add_le_add (min_le_left _ _) (min_le_left _ _)).trans (by linarith))
      ((add_le_add (min_le_right _ _) (min_le_right _ _)).trans (by linarith))
  rcases le_total η (dy 80) with ht|ht
  · have h₁ := add_nonneg hs.low.rare_nn hu
    have h₂ := add_nonneg hs.high.rare_nn hv
    have h₃ := add_nonneg hz he
    have hw : (rare (p-d)+u)^β+(rare (p+d)+v)^β ≤ 2*θ₀*(rare p+C+η)^β := by
      rcases min_le_iff.mp hr with hr|hr
      · exact two_powers h₁ h₂ h₃ (asymmetric hs hr he hu hv hc hu')
      have hf : Split (1-p) d := ⟨hs.1,hs.2.2,by linarith [hs.2.1]⟩
      have hI : I (1-p) d = I p d := by
        rw [I,I,J,J,H,H,sub_sub_cancel,show 1-p-d=1-(p+d) by ring,
          show 1-(1-p+d)=p-d by ring]; ring
      have hm (x : ℝ) : rare (1-x) = rare x := by rw [rare,rare,sub_sub_cancel,min_comm]
      have ha := asymmetric hf hr he hv hu (C := C) (by rw [hI,add_comm v];exact hc)
        (by rw [show 1-p-d=1-(p+d) by ring,H_eq,binEntropy_one_sub]; rw [H_eq] at hv'; exact hv')
      rw [show 1-p-d=1-(p+d) by ring,show 1-p+d=1-(p-d) by ring,hm,hm,hm] at ha
      rw [add_comm (_^β)]; exact two_powers h₂ h₁ h₃ ha
    apply (add_le_add (min_le_right _ _) (min_le_right _ _)).trans
    unfold T
    have h₄ := mul_le_mul_of_nonneg_left (add_noise hz he ht) hθ
    have h₅ := mul_le_of_le_one_left (sqrt_nonneg η) (by norm_num [θ₀] : θ₀ ≤ 1)
    linarith only [hw,h₄,h₅]
  · have h₁ := coarse hs.low (by linarith [hs.high.rare_nn]) ht hu'
    have h₂ := coarse hs.high (by linarith [hs.low.rare_nn]) ht hv'
    have h₃ : 0 ≤ θ₀*T p C := mul_nonneg hθ (mul_nonneg (by norm_num) (rpow_nonneg hz _))
    linarith only [h₁,h₂,h₃]

def Closure (θ : ℝ) : Prop :=
  ∀ {η p d u v C : ℝ}, 0 ≤ η → Split p d → 0 ≤ u → 0 ≤ v →
    C = I p d+(u+v)/2 → C+d*log 2 ≤ H p+η →
    u ≤ H (p-d)+η → v ≤ H (p+d)+η →
    best (p-d) u + best (p+d) v ≤ 2*(θ*best p C+√η)

theorem contract_four (ht : CompressionTest θ₀) : Closure θ₀ := by
  intro η p d u v C he hs hu hv hc hb hu' hv'
  by_cases h : Child.best p C ≤ T p C
  · rw [show best p C = Child.best p C from min_eq_left h]
    exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans
      (Child.contract_three ht he hs hu hv hc hb hu' hv')
  have hr := region hs.valid (by linarith [hs.I_nn]) h
  rw [show best p C = T p C from min_eq_right (le_of_not_ge h)]
  exact scarce he hs hr hu hv hc hu' hv'

end
end AKS701.Law.Fine

/-! Both child caps are now used in the packet induction. All wiring, mass,
radius and close-count definitions are the original ones from LawCompress. -/
namespace AKS701.Law.Fine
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
    have hlu : C (Law.lo x ∘ u) ≤ H (dens x-spread x)+η := by
      have hh := h.hi (Law.lo x ∘ u)
      rwa [dens_map,(side_dens x).1] at hh
    have hlv : C (Law.hi x ∘ v) ≤ H (dens x+spread x)+η := by
      have hh := h.hi (Law.hi x ∘ v)
      rwa [dens_map,(side_dens x).2] at hh
    have hc := ht he (split_ok x) (h.lo (Law.lo x ∘ u)) (h.lo (Law.hi x ∘ v))
      (C := branch C u v x) rfl (entropy_budget hr hb x) hlu hlv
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
end AKS701.Law.Fine
