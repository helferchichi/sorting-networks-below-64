import AKS701.LawPotential
import AKS701.LawProduct

/-! Fixed-height ordering tree. Recursing first on two halves and
comparing matched outputs last makes independence literal. One real
score per output suffices to order the approximating masks for all p. -/
namespace AKS701.Law
open Finset Real
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A] {a w : ℕ} {p φ σ : ℝ}

structure PathLaw (q : ℝ → ℝ) : Prop where
  cont : Continuous q
  zero : q 0 = 0
  one : q 1 = 1
  maps : ∀ x : ℝ, valid x → valid (q x)
  grows : ∀ x y : ℝ, valid x → valid y → x < y → q x < q y

theorem PathLaw.left {q : ℝ → ℝ} (h : PathLaw q) : PathLaw (sqLo ∘ q) := by
  have := h.cont
  refine ⟨by unfold sqLo; fun_prop,by simp [sqLo,h.zero],by simp [sqLo,h.one],
    fun x hx => (h.maps x hx).sqLo,?_⟩
  intro x y hx hy hxy
  change q x*q x < q y*q y
  nlinarith [(h.maps x hx).1,h.grows x y hx hy hxy]

theorem PathLaw.right {q : ℝ → ℝ} (h : PathLaw q) : PathLaw (sqHi ∘ q) := by
  have := h.cont
  refine ⟨by unfold sqHi; fun_prop,by simp [sqHi,h.zero],by simp [sqHi,h.one]; linarith,
    fun x hx => (h.maps x hx).sqHi,?_⟩
  intro x y hx hy hxy
  change 2*q x-q x*q x < 2*q y-q y*q y
  have h₁ := h.grows x y hx hy hxy
  nlinarith [mul_pos (sub_pos.mpr h₁)
    (show 0 < 2-q x-q y by linarith [(h.maps y hy).2])]

theorem PathLaw.crossing {q : ℝ → ℝ} (h : PathLaw q) :
    ∃ t : ℝ, ∀ p : ℝ, valid p → (t ≤ p ↔ 1/2 ≤ q p) := by
  have hh := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) h.cont.continuousOn
    (show (1:ℝ)/2 ∈ Set.Icc (q 0) (q 1) by rw [h.zero,h.one]; constructor <;> norm_num)
  obtain ⟨t,ht,he⟩ := hh
  refine ⟨t,fun p hp => ?_⟩
  rw [← he]
  rcases lt_trichotomy t p with h₁|h₁|h₁
  · exact iff_of_true h₁.le (h.grows _ _ ht hp h₁).le
  · simp [h₁]
  · exact iff_of_false h₁.not_ge (h.grows _ _ hp ht h₁).not_ge

structure Polar (a : ℕ) (φ : ℝ) (f : Bits A → Bits A) (q : A → ℝ → ℝ) : Prop where
  net : Net a f
  paths : ∀ i, PathLaw (q i)
  law : ∀ (p : ℝ) (i : A), av p (fun x => val (f x i)) = q i p
  decay : ∀ p, valid p → ∑ i, P (q i p) ≤ N A*φ^a*P p

def wing (f : Bits A → Bits A) (x : Duo A) :=
  pair (join (f (side x false)) (f (side x true)))
def wingQ (q : A → ℝ → ℝ) (i : Bool × A) : ℝ → ℝ :=
  if i.1 then sqHi ∘ q i.2 else sqLo ∘ q i.2

theorem Polar.step {f : Bits A → Bits A} {q : A → ℝ → ℝ} (h : Polar a φ f q)
    (ht : OrderingTest φ) (hφ : 0 ≤ φ) : Polar (a+1) φ (wing f) (wingQ q) := by
  refine ⟨(h.net.parallel h.net).seq (Net.compare A),?_,?_,?_⟩
  · rintro ⟨b,i⟩; cases b
    · exact (h.paths i).left
    · exact (h.paths i).right
  · rintro p ⟨b,i⟩; cases b
    · exact (av_min p (fun x => f x i)).trans (congrArg₂ (·*·) (h.law p i) (h.law p i))
    · have he := av_max p (fun x => f x i)
      rw [h.law] at he; exact he
  · intro p hp
    rw [sum_two,← sum_add_distrib,Ntwo]
    apply (sum_le_sum (s := univ) (fun i _ => ht (q i p) ((h.paths i).maps p hp))).trans
    rw [← mul_sum,pow_succ]
    apply (mul_le_mul_of_nonneg_left (h.decay p hp) (by positivity : (0:ℝ) ≤ 2*φ)).trans
    exact le_of_eq (by ring)

theorem polar (ht : OrderingTest φ) (hφ : 0 ≤ φ) (a w : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A), Fintype.card A = 2^a*w ∧
      ∃ f q, Polar (A := A) a φ f q := by
  induction a with
  | zero =>
    refine ⟨Fin w,inferInstance,inferInstance,by simp,id,fun _ => id,Net.identity _ _,
      fun _ => ⟨continuous_id,rfl,rfl,fun _ h => h,fun _ _ _ _ h => h⟩,av_val,?_⟩
    intro p _
    simp [N]
  | succ a ih =>
    obtain ⟨A,t,e,hA,f,q,h⟩ := ih
    refine ⟨Bool × A,inferInstance,inferInstance,?_,_,_,h.step ht hφ⟩
    rw [Fintype.card_prod,Fintype.card_bool,hA,pow_succ]; ring

def threshold (t : A → ℝ) (p : ℝ) : Bits A := fun i => decide (t i ≤ p)

theorem Polar.masks {f : Bits A → Bits A} {q : A → ℝ → ℝ} (h : Polar a φ f q)
    (hφ : 0 ≤ φ) (hσ : φ^a ≤ σ) :
    ∃ t : A → ℝ, ∀ p, valid p →
      av p (fun x => ham (f x) (threshold t p)) ≤ N A*(4*σ*√(rare p)) := by
  choose t ht using fun i => (h.paths i).crossing
  refine ⟨t,fun p hp => ?_⟩
  have he (i : A) : av p (fun x => delta (f x i) (threshold t p i)) = rare (q i p) := by
    have hm := av_delta p (fun x => f x i)
    rw [h.law] at hm
    simpa only [threshold,ht i p hp] using hm
  rw [show av p (fun x => ham (f x) (threshold t p)) =
    ∑ i, av p (fun x => delta (f x i) (threshold t p i)) from
      av_sum p (fun i x => delta (f x i) (threshold t p i))]
  simp only [he]
  apply (sum_le_sum (s := univ) (fun i _ => ((h.paths i).maps p hp).P_lo)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h.decay p hp) (by norm_num : (0:ℝ) ≤ 4)).trans
  have hw := mul_le_mul_of_nonneg_left hp.P_hi (by positivity : 0 ≤ φ^a)
  have ht' := mul_le_mul_of_nonneg_right hσ (sqrt_nonneg (rare p))
  linarith [mul_le_mul_of_nonneg_left (hw.trans ht') (Nnonneg A)]
end
end AKS701.Law
