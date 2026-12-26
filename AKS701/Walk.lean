import AKS.Chvatal.Lemma63
import Mathlib.Tactic

/-!
# Exponential estimates for finite reflected Bernoulli walks

No limit process is needed. For the large-witness estimate the test
function exp(t*a) exp(t*x) - t exp(t*p) x is increasing on x ≥ 0.
Stochastic growth of the finite maximum and a one-step inequality for this
test function give the desired bound at *every* horizon. For small witnesses
we propagate a bound at a moving threshold c directly by induction.
-/

namespace AKS701.Walk
open Real
noncomputable section

variable {p a t : ℝ} {n : ℕ}

def Prob (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

def move (a b x : ℝ) := max 0 (x+b-a)
def T (p a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (1-p)*f (move a 0 x) + p*f (move a 1 x)

/-- Expectation of f of the maximum, allowing the empty prefix. -/
def E (p a : ℝ) : ℕ → (ℝ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => E p a n (T p a f)

theorem T_mono (hp : Prob p) {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x ≤ g x) (x : ℝ) :
    T p a f x ≤ T p a g x :=
  add_le_add (mul_le_mul_of_nonneg_left (h _ (le_max_left _ _)) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (h _ (le_max_left _ _)) hp.1)

theorem mono (hp : Prob p) {f g : ℝ → ℝ} (h : ∀ x, 0 ≤ x → f x ≤ g x) :
    E p a n f ≤ E p a n g := by
  induction n generalizing f g with
  | zero => exact h 0 le_rfl
  | succ n ih => exact ih fun x _ => T_mono hp h x

@[simp] theorem const (p a : ℝ) (n : ℕ) (c : ℝ) : E p a n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : T p a (fun _ => c) = fun _ => c := by funext; unfold T; ring
    rw [E, this, ih]

theorem lin (p a : ℝ) (n : ℕ) (u v w : ℝ) (f g : ℝ → ℝ) :
    E p a n (fun x => u*f x + v*g x + w) = u*E p a n f + v*E p a n g + w := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have h : T p a (fun x => u*f x + v*g x + w) = fun x => u*T p a f x + v*T p a g x + w := by
      funext
      simp only [T]
      ring
    simp only [E, h, ih]

theorem scale (p a : ℝ) (n : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    E p a n (fun x => u*f x) = u*E p a n f := by
  simpa using lin p a n u 0 0 f f

theorem add (p a : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    E p a n (fun x => f x+g x) = E p a n f + E p a n g := by
  simpa using lin p a n 1 1 0 f g

theorem nonneg (hp : Prob p) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ E p a n f := by
  simpa using mono (n := n) (a := a) (f := fun _ => 0) (g := f) hp (fun x _ => hf x)

def Rising (f : ℝ → ℝ) : Prop := ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y

theorem rising_T (hp : Prob p) {f : ℝ → ℝ} (hf : Rising f) : Rising (T p a f) := by
  intro x y _ h
  have hm (b : ℝ) : f (move a b x) ≤ f (move a b y) :=
    hf _ _ (le_max_left _ _) (max_le_max le_rfl (by linarith))
  exact add_le_add (mul_le_mul_of_nonneg_left (hm 0) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (hm 1) hp.1)

theorem horizon (hp : Prob p) {f : ℝ → ℝ} (hf : Rising f) :
    E p a n f ≤ E p a n (T p a f) := by
  induction n generalizing f with
  | zero =>
    have h (b : ℝ) := hf 0 (move a b 0) le_rfl (le_max_left _ _)
    simp only [E,T]
    linarith [mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left (h 1) hp.1]
  | succ n ih => exact ih (rising_T hp hf)

theorem tangent (x y : ℝ) : exp y * (1 + (x-y)) ≤ exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (exp_pos y).le
  rw [← exp_add, show y + (x-y) = x by ring] at h
  linarith

def delta (t a p : ℝ) := exp (t*a)-1-p*(exp t-1)
def ratio (t a p : ℝ) := (exp (t*a)-exp (t*p))/delta t a p

private def test (t a p x : ℝ) :=
  exp (t*a)*exp (t*x) + (-(t*exp (t*p)))*x + 0

private theorem test_rising (ht : 0 ≤ t) (ha : p ≤ a) : Rising (test t a p) := by
  intro x y hx hxy
  have h := tangent (t*y) (t*x)
  have h1 : 1 ≤ exp (t*x) := Real.one_le_exp_iff.mpr (mul_nonneg ht hx)
  have h2 : exp (t*p) ≤ exp (t*a) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha ht)
  have h3 : exp (t*p) ≤ exp (t*a)*exp (t*x) :=
    h2.trans (le_mul_of_one_le_right (exp_pos _).le h1)
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg ht (sub_nonneg.mpr hxy))
  unfold test
  linarith [mul_le_mul_of_nonneg_left h (exp_pos (t*a)).le]

private theorem test_step (t a p b x : ℝ) :
    test t a p (move a b x) ≤
    exp (t*x)*exp (t*b) - t*exp (t*p)*(x+b-p) + exp (t*a) - exp (t*p) := by
  unfold move test
  rcases le_total 0 (x+b-a) with h|h
  · rw [max_eq_right h, ← exp_add, ← exp_add,
      show t*a+t*(x+b-a)=t*x+t*b by ring]
    linarith [tangent (t*a) (t*p)]
  · rw [max_eq_left h, mul_zero, exp_zero, ← exp_add]
    linarith [tangent (t*x+t*b) (t*p)]

/-- Finite replacement for the infinite-walk argument in the research note. -/
theorem large (hp : Prob p) (ht : 0 ≤ t) (ha : p ≤ a) (hd : 0 < delta t a p) (n : ℕ) :
    E p a n (fun x => exp (t*x)) ≤ ratio t a p := by
  let U := 1+p*(exp t-1)
  let V := -(t*exp (t*p))
  let W := exp (t*a)-exp (t*p)
  have h (x : ℝ) (_ : 0 ≤ x) :
      T p a (test t a p) x ≤ U*exp (t*x) + V*x + W := by
    have h0 := test_step t a p 0 x
    have h1 := test_step t a p 1 x
    rw [mul_zero, exp_zero] at h0
    rw [mul_one] at h1
    unfold T U V W
    linarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left h1 hp.1]
  have hw := (horizon (a := a) (n := n) hp (test_rising ht ha)).trans (mono hp h)
  unfold test at hw
  rw [lin p a n (exp (t*a)) (-(t*exp (t*p))) 0 (fun x => exp (t*x)) (fun x => x),
    lin p a n U V W (fun x => exp (t*x)) (fun x => x)] at hw
  unfold ratio
  apply (le_div_iff₀ hd).mpr
  unfold U V W at hw
  unfold delta
  linarith

/-- Positive part of the maximum after charging a threshold c. -/
def excess (t c x : ℝ) := exp (t * max 0 (x-c))

private theorem extend_threshold (hp : Prob p)
    (h : E p a n (excess t 0) ≤ 1 + exp (-(2*t*0))) {c : ℝ} (hc : c < 0) :
    E p a n (excess t c) ≤ 1 + exp (-(2*t*c)) := by
  have hh : E p a n (excess t c) ≤ E p a n (fun x => exp (-t*c)*excess t 0 x) := by
    apply mono hp
    intro x hx
    unfold excess
    rw [sub_zero, max_eq_right hx, max_eq_right (by linarith : 0 ≤ x-c), ← exp_add]
    apply le_of_eq; congr 1; ring
  rw [scale] at hh
  norm_num at h
  rw [show -(2*t*c) = -t*c + -t*c by ring, exp_add]
  linarith [sq_nonneg (exp (-t*c)-1), mul_le_mul_of_nonneg_left h (exp_pos (-t*c)).le]

theorem small (hp : Prob p) (ht : 0 ≤ t)
    (hs : 1-p+p*exp (2*t) ≤ exp (2*t*a)) (n : ℕ) (c : ℝ) :
    E p a n (excess t c) ≤ 1 + exp (-(2*t*c)) := by
  induction n generalizing c with
  | zero =>
    rw [E,excess]
    by_cases hc : 0 ≤ c
    · rw [max_eq_left (by linarith : 0-c ≤ 0), mul_zero, exp_zero]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [max_eq_right (by linarith : 0 ≤ 0-c)]
      have hh : t*(0-c) ≤ -(2*t*c) := by nlinarith
      exact (exp_le_exp.mpr hh).trans (le_add_of_nonneg_left zero_le_one)
  | succ n ih =>
    have main (u : ℝ) (hu : 0 ≤ u) :
        E p a (n+1) (excess t u) ≤ 1 + exp (-(2*t*u)) := by
      have he (x b : ℝ) : excess t u (move a b x) = excess t (u+a-b) x := by
        unfold move excess
        congr 2
        rcases le_total 0 (x+b-a) with h|h
        · rw [max_eq_right h]; congr 1; ring
        · rw [max_eq_left h, max_eq_left (by linarith : 0-u ≤ 0),
            max_eq_left (by linarith : x-(u+a-b) ≤ 0)]
      have e : T p a (excess t u) =
          fun x => (1-p)*excess t (u+a) x + p*excess t (u+a-1) x + 0 := by
        funext; simp only [T,he,sub_zero,add_zero]
      rw [E, e, lin _ _ _ _ _ _ (excess t (u+a)) (excess t (u+a-1))]
      have h0 := mul_le_mul_of_nonneg_left (ih (u+a)) (sub_nonneg.mpr hp.2)
      have h1 := mul_le_mul_of_nonneg_left (ih (u+a-1)) hp.1
      rw [show -(2*t*(u+a-1)) = -(2*t*(u+a)) + 2*t by ring, exp_add] at h1
      have hh := mul_le_mul_of_nonneg_left hs (exp_pos (-(2*t*(u+a)))).le
      rw [← exp_add, show -(2*t*(u+a))+2*t*a = -(2*t*u) by ring] at hh
      linarith
    exact (le_or_gt 0 c).elim (main c) (extend_threshold hp (main 0 le_rfl))

/-- The unnormalised hyperbolic cosine, used to handle both directions. -/
def symExp (t x : ℝ) := exp (t*x) + exp (-t*x)

theorem two_le_sym (t x : ℝ) : 2 ≤ symExp t x := by
  unfold symExp
  linarith [Real.add_one_le_exp (t*x), Real.add_one_le_exp (-t*x)]

theorem reflect (t x : ℝ) : symExp t (max 0 x) ≤ symExp t x := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h, show symExp t 0 = 2 by norm_num [symExp]]
    exact two_le_sym _ _

theorem mgf (hp : Prob p) (t x : ℝ) :
    (1-p)*exp (t*(x+0-p)) + p*exp (t*(x+1-p)) ≤ exp (t^2/8)*exp (t*x) := by
  have h := mul_le_mul_of_nonneg_left
    (Chvatal.bernoulli_one_sub_add_mul_exp_le (t := t) hp.1 hp.2) (exp_pos (t*(x-p))).le
  rw [← exp_add, show t*(x-p)+(p*t+t^2/8) = t^2/8+t*x by ring, exp_add] at h
  rw [add_zero, show t*(x+1-p) = t*(x-p)+t by ring, exp_add]
  linarith

theorem centered (hp : Prob p) (t : ℝ) (n : ℕ) :
    E p p n (symExp t) ≤ 2*exp (n*t^2/8) := by
  induction n with
  | zero => norm_num [E,symExp]
  | succ n ih =>
    have ht (x : ℝ) (_ : 0 ≤ x) : T p p (symExp t) x ≤ exp (t^2/8)*symExp t x := by
      unfold T move
      apply (add_le_add (mul_le_mul_of_nonneg_left (reflect t (x+0-p)) (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left (reflect t (x+1-p)) hp.1)).trans
      have h := mgf hp (-t) x
      rw [neg_sq] at h
      unfold symExp
      linarith [mgf hp t x]
    rw [E]
    apply (mono (n := n) hp ht).trans
    rw [scale, Nat.cast_succ, show ((n:ℝ)+1)*t^2/8 = t^2/8 + n*t^2/8 by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left ih (exp_pos (t^2/8)).le]

theorem bulk (hp : Prob p) (t : ℝ) (n : ℕ) :
    E p p n (fun x => E (1-p) (1-p) n (fun y => exp (t*max x y))) ≤
    4*exp (n*t^2/8)-2 := by
  have hp' : Prob (1-p) := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have h (x : ℝ) (_ : 0 ≤ x) :
      E (1-p) (1-p) n (fun y => exp (t*max x y)) ≤
      (1:ℝ)*symExp t x + 0*symExp t x + (2*exp (n*t^2/8)-2) := by
    have ht (y : ℝ) (_ : 0 ≤ y) : exp (t*max x y) ≤
        1*symExp t y + 0*symExp t y + (symExp t x-2) := by
      rcases le_total y x with hy|hy
      · rw [max_eq_left hy]; have hh := two_le_sym t y
        simp only [one_mul,zero_mul,add_zero,symExp] at *
        linarith [exp_pos (-t*x)]
      · rw [max_eq_right hy]; have hh := two_le_sym t x
        simp only [one_mul,zero_mul,add_zero,symExp] at *
        linarith [exp_pos (-t*y)]
    apply (mono (a := 1-p) (n := n) hp' ht).trans
    rw [lin _ _ _ _ _ _ (symExp t) (symExp t)]
    linarith [centered hp' t n]
  apply (mono (a := p) (n := n) hp h).trans
  rw [lin _ _ _ _ _ _ (symExp t) (symExp t)]
  linarith [centered hp t n]

end
end AKS701.Walk
