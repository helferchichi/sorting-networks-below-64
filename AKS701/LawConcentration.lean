import AKS701.LawProduct
import AKS701.LawMass
import AKS701.LawEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A bounded-difference inequality on finite Bernoulli products,
proved by eliminating one coordinate at a time, followed by the
one-shuffle-for-all-centers argument. -/
namespace AKS701.Law
open Finset Real
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {p t : ℝ} {n : ℕ}

def Stable (f : Bits A → ℝ) := ∀ x y, f x ≤ f y + ham x y

theorem Net.stable {f : Bits A → Bits B} (hf : Net n f) (z : Bits B) :
    Stable (fun x => ham (f x) z) := by
  intro x y
  exact (ham_tri _ _ _).trans (by linarith [hf.nonexp x y] : ham (f x) (f y)+ham (f y) z ≤ _)

def moment (p t : ℝ) (f : Bits A → ℝ) := av p (fun x => exp (t * (f x-av p f)))

theorem chord (t x : ℝ) (hx : |x| ≤ 1) :
    exp (t*x) ≤ (1+x)/2 * exp t + (1-x)/2 * exp (-t) := by
  have hc := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1+x)/2 by linarith [(abs_le.mp hx).1])
    (show 0 ≤ (1-x)/2 by linarith [(abs_le.mp hx).2]) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
    show (1+x)/2*t+(1-x)/2*(-t) = t*x by ring] at hc
  exact hc

theorem centered_pair (hp : valid p) {a b m : ℝ} (hab : |a-b| ≤ 1) (hm : m = (1-p)*a+p*b)
    (t : ℝ) : (1-p)*exp (t*(a-m))+p*exp (t*(b-m)) ≤ exp (t^2/2) := by
  have hl : |a-m| ≤ 1 := by
    rw [show a-m = p*(a-b) by rw [hm]; ring,abs_mul,abs_of_nonneg hp.1]
    exact mul_le_one₀ hp.2 (abs_nonneg _) hab
  have hr : |b-m| ≤ 1 := by
    rw [show b-m = (1-p)*(b-a) by rw [hm]; ring,abs_mul,abs_of_nonneg hp.flip.1,abs_sub_comm]
    exact mul_le_one₀ hp.flip.2 (abs_nonneg _) hab
  refine le_trans ?_ (cosh_le_exp_half_sq t)
  rw [cosh_eq]
  apply (add_le_add (mul_le_mul_of_nonneg_left (chord t _ hl) hp.flip.1)
    (mul_le_mul_of_nonneg_left (chord t _ hr) hp.1)).trans
  rw [hm]; exact le_of_eq (by ring)

def front (b : Bool) (x : Bits (Fin n)) : Bits (Fin (n+1)) := Fin.cons b x

theorem av_front (p : ℝ) (f : Bits (Fin (n+1)) → ℝ) :
    av p f = (1-p)*av p (fun x => f (front false x)) + p*av p (fun x => f (front true x)) := by
  let e : Bool × Bits (Fin n) ≃ Bits (Fin (n+1)) := Fin.consEquiv (fun _ => Bool)
  have he (b : Bool) (x : Bits (Fin n)) :
      prob p (e (b,x))*f (e (b,x)) = atom p b*(prob p x*f (front b x)) := by
    change prob p (front b x)*f (front b x) = _
    rw [prob,Fin.prod_univ_succ]
    simp [front,prob,mul_assoc]
  unfold av
  rw [← Equiv.sum_comp e (fun x => prob p x*f x),Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  simp only [he,← mul_sum,atom,Bool.false_eq_true,↓reduceIte]

theorem Stable.front {f : Bits (Fin (n+1)) → ℝ} (hf : Stable f) (b : Bool) :
    Stable (fun x => f (Law.front b x)) := by
  intro x y
  apply (hf _ (Law.front b y)).trans; rw [ham,Fin.sum_univ_succ]; simp [Law.front,delta,ham]

theorem av_adjacent (hp : valid p) {f : Bits (Fin (n+1)) → ℝ} (hf : Stable f)
    (a b : Bool) : av p (fun x => f (front a x)) ≤ av p (fun x => f (front b x))+1 := by
  have h : ∀ x : Bits (Fin n), f (front a x) ≤ f (front b x)+1 := by
    intro x
    apply (hf _ _).trans
    apply add_le_add_right
    rw [ham,Fin.sum_univ_succ]
    simpa [front,delta] using delta_le a b
  simpa only [av_add,av_const] using av_mono hp h

theorem moment_shift (f : Bits A → ℝ) (p t m : ℝ) :
    av p (fun x => exp (t*(f x-m))) = exp (t*(av p f-m))*moment p t f := by
  unfold moment av
  rw [mul_sum]
  apply sum_congr rfl; intro x _
  rw [mul_left_comm (exp _),← exp_add]
  congr 2; ring_nf

theorem moment_fin (hp : valid p) (t : ℝ) {f : Bits (Fin n) → ℝ} (hf : Stable f) :
    moment p t f ≤ exp ((n:ℝ)*t^2/2) := by
  induction n with
  | zero =>
    have h : f = fun _ => f (fun _ => false) := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [h]; simp [moment,av_const]
  | succ n ih =>
    let f₀ := fun x => f (front false x)
    let f₁ := fun x => f (front true x)
    have hh : |av p f₀-av p f₁| ≤ 1 := by
      have h₀ : av p f₀ ≤ av p f₁+1 := av_adjacent hp hf false true
      have h₁ : av p f₁ ≤ av p f₀+1 := av_adjacent hp hf true false
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have hc := centered_pair hp hh (av_front p f) t
    rw [moment,av_front,moment_shift f₀,moment_shift f₁]
    apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (hf.front false))
      (exp_pos _).le) hp.flip.1) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ih (hf.front true)) (exp_pos _).le) hp.1)).trans
    rw [← mul_assoc,← mul_assoc p,← add_mul]
    apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
    rw [← exp_add,Nat.cast_succ]; exact le_of_eq (congrArg exp (by ring))

theorem moment_le (hp : valid p) (t : ℝ) {f : Bits A → ℝ} (hf : Stable f) :
    moment p t f ≤ exp (N A*t^2/2) := by
  let e := Fintype.equivFin A
  have hs : Stable (fun x : Bits (Fin (Fintype.card A)) => f (x ∘ e)) := by
    intro x y; simpa only [ham_map] using hf (x ∘ e) (y ∘ e)
  have h := moment_fin hp t hs
  rw [moment,av_map p e f,av_map p e (fun x => exp (t*(f x-av p f)))] at h
  exact h

theorem uniform_centers (s : Finset (Bits A)) (f : Bits A → Bits A → ℝ)
    (hf : ∀ z, Stable (f z)) (ht : 0 < t) (hs : (#s:ℝ)*(N A+1) ≤ exp (N A*t^2/2)) :
    ∃ e : Equiv.Perm A, ∀ z ∈ s, f z (z ∘ e) ≤ av (dens z) (f z)+N A*t := by
  let g (z x : Bits A) := exp (t*(f z x-av (dens z) (f z)))
  have he (z : Bits A) : (𝔼 e : Equiv.Perm A, g z (z ∘ e)) ≤ (N A+1)*exp (N A*t^2/2) :=
    (shuffle_prob z (g z) (fun _ => (exp_pos _).le)).trans
      (mul_le_mul_of_nonneg_left (moment_le (dens_valid z) t (hf z)) (by linarith [Nnonneg A]))
  obtain ⟨e,h⟩ := min_expect (fun e : Equiv.Perm A => ∑ z ∈ s, g z (z ∘ e))
  rw [expect_sum_comm] at h
  have hh := h.trans (sum_le_sum (s := s) (fun z _ => he z))
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hh
  have hm := hh.trans (mul_le_mul_of_nonneg_right hs (exp_pos _).le)
  rw [← exp_add] at hm
  refine ⟨e,fun z hz => ?_⟩
  have hw := (single_le_sum (f := fun z => g z (z ∘ e)) (fun _ _ => (exp_pos _).le) hz).trans hm
  have hw' := exp_le_exp.mp hw
  apply le_of_mul_le_mul_left _ ht
  linarith

end
end AKS701.Law
