import AKS701.Walk

/-! A discrete convexity invariant. Besides monotonicity we require
    preservation of two-point weak majorization. It is stable under
    reflection at 0, Bernoulli transitions and taking a maximum with
    the other independent side of the bulk walk. -/

namespace AKS701
open Walk Real
noncomputable section

structure Good (f : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  mono : Monotone f
  cross : ∀ {x y z w}, x ≤ y → x ≤ z → y+z ≤ x+w → f y+f z ≤ f x+f w

namespace Good

variable {f : ℝ → ℝ} {p t a : ℝ}

theorem exponential (ht : 0 ≤ t) : Good (fun x => exp (t*x)) := by
  have hm : Monotone (fun x => exp (t*x)) :=
    fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht)
  refine ⟨fun _ => (exp_pos _).le,hm,?_⟩
  intro x y z w xy xz hs
  have h := mul_nonneg (sub_nonneg.mpr (hm xy)) (sub_nonneg.mpr (hm xz))
  have h' : exp (t*y) * exp (t*z) ≤ exp (t*x) * exp (t*w) := by
    rw [← exp_add, ← exp_add, ← mul_add, ← mul_add]
    exact hm hs
  apply le_of_mul_le_mul_left _ (exp_pos (t*x))
  dsimp only at h ⊢
  linarith

theorem floor (hf : Good f) (c : ℝ) : Good (fun x => f (max c x)) := by
  refine ⟨fun _ => hf.pos _,fun _ _ h => hf.mono (max_le_max le_rfl h),?_⟩
  intro x y z w xy xz hs
  apply hf.cross (max_le_max le_rfl xy) (max_le_max le_rfl xz)
  rcases le_total c y with hy|hy
  · rcases le_total c z with hz|hz
    · rw [max_eq_right hy,max_eq_right hz]
      exact hs.trans (add_le_add (le_max_right _ _) (le_max_right _ _))
    · rw [max_eq_left hz,add_comm]
      exact add_le_add (le_max_left _ _) (max_le_max le_rfl (by linarith))
  · rw [max_eq_left hy]
    exact add_le_add (le_max_left _ _) (max_le_max le_rfl (by linarith))

theorem shift (hf : Good f) (b a : ℝ) : Good (fun x => f (x+b-a)) := by
  refine ⟨fun _ => hf.pos _,fun _ _ h => hf.mono (by linarith),?_⟩
  exact fun {_ _ _ _} h k l => hf.cross (by linarith) (by linarith) (by linarith)

theorem excess_good (ht : 0 ≤ t) (c : ℝ) : Good (excess t c) := by
  simpa only [excess,add_zero] using (((exponential ht).floor 0).shift 0 c)

theorem next (hf : Good f) (hp : Prob p) (a : ℝ) : Good (T p a f) := by
  have g (b : ℝ) : Good (fun x => f (move a b x)) := (hf.floor 0).shift b a
  have h0 := sub_nonneg.mpr hp.2
  refine ⟨fun x => add_nonneg (mul_nonneg h0 (hf.pos _)) (mul_nonneg hp.1 (hf.pos _)),
    fun _ _ h => add_le_add (mul_le_mul_of_nonneg_left ((g 0).mono h) h0)
      (mul_le_mul_of_nonneg_left ((g 1).mono h) hp.1),?_⟩
  intro x y z w xy xz hs
  have h := add_le_add (mul_le_mul_of_nonneg_left ((g 0).cross xy xz hs) h0)
    (mul_le_mul_of_nonneg_left ((g 1).cross xy xz hs) hp.1)
  unfold T
  linarith only [h]

theorem frame {F : ℝ → ℝ → ℝ} (hF : ∀ y, Good (fun x => F x y))
    (hp : Prob p) (a : ℝ) (n : ℕ) :
    Good (fun x => E p a n (F x)) := by
  refine ⟨fun x => Walk.nonneg hp (fun y => (hF y).pos x),
    fun x y h => Walk.mono hp (fun z _ => (hF z).mono h),?_⟩
  intro x y z w xy xz hs
  rw [← Walk.add,← Walk.add]
  exact Walk.mono hp fun u _ => (hF u).cross xy xz hs

/-- Two indicators from a pair enter the walk in order, so the second
    can only increase the marginal contribution of the first. -/
theorem steps (hf : Good f) (a x : ℝ) :
    f (move a 1 (move a 0 x)) + f (move a 0 (move a 1 x)) ≤
      f (move a 0 (move a 0 x)) + f (move a 1 (move a 1 x)) := by
  have hm : move a 0 x ≤ move a 1 x := max_le_max le_rfl (by linarith)
  have h := (hf.floor 0).cross
    (x := move a 0 x + 0 - a) (y := move a 0 x + 1 - a)
    (z := move a 1 x + 0 - a) (w := move a 1 x + 1 - a)
    (by linarith) (by linarith) (by linarith)
  exact h

end Good
end
end AKS701
