import AKS701.LawGate
import AKS701.LawMass
import AKS701.LawPotential

/-! Induction on the height of the complete compression tree. The two
children reuse the same successful construction on disjoint wires, with
independently chosen input permutations. Centers are never gates. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {a w : ℕ} {R η θ σ : ℝ}

def CloseCount (x z : Bits A) : Prop :=
  (num z:ℝ) ≤ 2*num x ∧ N A-num z ≤ 2*(N A-num x)
def radius (a : ℕ) (θ η q : ℝ) := 8*θ^a*q + 128*(1-θ^a)*√η

structure Packed (a : ℕ) (R θ η : ℝ) (C : Bits A → ℝ) (f : Bits A → Bits A)
    (s : Finset (Bits A)) : Prop where
  net : Net a f
  mass : Budget C R η
  lo : ∀ x, 0 ≤ C x
  hi : ∀ x, C x ≤ H (dens x) + η
  count : #s ≤ 2^(2^a)
  cover : ∀ x, ∃ z ∈ s, CloseCount x z ∧ ham (f x) z ≤ N A*radius a θ η (W (dens x) (C x))

theorem CloseCount.pop {x z : Bits A} (h : CloseCount x z) : rare (dens z) ≤ 2*rare (dens x) := by
  have he (t : Bits A) : N A*rare (dens t) = min (num t:ℝ) (N A-num t) := by
    rw [rare,mul_min_of_nonneg _ _ (Nnonneg A),mul_sub,mul_one,dens_eq]
  apply le_of_mul_le_mul_left _ (Npos A)
  rw [he,mul_left_comm,he,mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  exact min_le_min h.1 h.2

theorem seed (hn : N A ≤ R) (he : 0 ≤ η) (h : 5*log (R+1) ≤ N A*η) (θ : ℝ) :
    Packed 0 R θ η (fun _ : Bits A => 0) id {fun _ => false,fun _ => true} := by
  refine ⟨Net.identity _ _,leaf_budget hn h,fun _ => le_rfl,?_,?_,?_⟩
  · intro x; linarith [(dens_valid x).H_lower,(dens_valid x).X_nn]
  · exact (card_insert_le _ _).trans (by simp)
  intro x
  have ht := mul_le_mul_of_nonneg_left (dens_valid x).W_lo (Nnonneg A)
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

theorem radius_step (hθ : 0 ≤ θ) (ht : θ ≤ 15/16) {r q t : ℝ} (hr : q+t ≤ 2*(θ*r+√η)) :
    radius a θ η q + radius a θ η t ≤ 2*radius (a+1) θ η r := by
  have hh := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 8*θ^a)
  have hx := mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ θ^a*√η)
  unfold radius; rw [pow_succ]; linarith

theorem Packed.next {C : Bits A → ℝ} {f : Bits A → Bits A} {s : Finset (Bits A)}
    (h : Packed a R θ η C f s) (ht : CompressionTest θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16)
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
    have hc := contract ht hθ he (split_ok x) (h.lo (Law.lo x ∘ u)) (h.lo (Law.hi x ∘ v))
      (C := branch C u v x) rfl (entropy_budget hr hb x)
    have ha := mul_le_mul_of_nonneg_left (radius_step (a := a) hθ hu hc) (Nnonneg A)
    dsimp only [f']; rw [ham_join,Ntwo]; linarith

theorem packed (ht : CompressionTest θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16) (he : 0 ≤ η)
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

/-- Final statement used by the second tree. -/
def Compressed (A : Type) [Fintype A] (a : ℕ) (σ η : ℝ) :=
  ∃ (f : Bits A → Bits A) (s : Finset (Bits A)), Net a f ∧ #s ≤ 2^(2^a) ∧
    ∀ x, ∃ z ∈ s, rare (dens z) ≤ 2*rare (dens x) ∧
      ham (f x) z ≤ N A * (16*σ*√(rare (dens x)) + 136*√η)

theorem compress (ht : CompressionTest θ) (hθ : 0 ≤ θ) (hu : θ ≤ 15/16) (he : 0 ≤ η)
    (hw : 0 < w) (h : 5*log (↑(2^a*w:ℕ)+1) ≤ w*η) (hσ : θ^a ≤ σ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A),
      Fintype.card A = 2^a*w ∧ Compressed A a σ η := by
  obtain ⟨A,t,e,r,hA,C,f,s,hp⟩ := packed (a := a) ht hθ hu he hw le_rfl h
  refine ⟨A,t,e,r,hA,f,s,hp.net,hp.count,?_⟩
  intro x
  obtain ⟨z,hz,hs,hh⟩ := hp.cover x
  refine ⟨z,hz,hs.pop,hh.trans (mul_le_mul_of_nonneg_left ?_ (Nnonneg A))⟩
  have ha := mul_le_mul_of_nonneg_left ((dens_valid x).W_hi he (hp.hi x)) (by positivity : 0 ≤ θ^a)
  have hb := mul_le_mul_of_nonneg_right hσ (sqrt_nonneg (rare (dens x)))
  unfold radius; linarith [sqrt_nonneg η,show 0 ≤ θ^a*√η by positivity]
end
end AKS701.Law
