import AKS701.Rectangle

/-! Cyclic allocation of row-order intervals, relabelling of balanced
families and the grouping identity for unequal packet sizes. -/
namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {a b k q w m n : ℕ}

def load (w b : ℕ) (i : Fin w) := (b+i.val)/w
def stripe (w a b : ℕ) (i : Fin w) := load w b i - load w a i

theorem load_mono (h : a ≤ b) : load w a ≤ load w b :=
  fun _ => Nat.div_le_div_right (Nat.add_le_add_right h _)

@[simp] theorem load_zero (i : Fin w) : load w 0 i = 0 := by
  simp [load,Nat.div_eq_of_lt i.isLt]

theorem load_total (hw : 0 < w) (b : ℕ) : amount (load w b) = b := by
  induction b with
  | zero => simp [amount]
  | succ b ih =>
    let f (i : Fin (w+1)) := (b+i.val)/w
    have h₁ := Fin.sum_univ_succ f
    have h₂ := Fin.sum_univ_castSucc f
    have h := h₁.symm.trans h₂
    have he (i : Fin w) : f i.succ = load w (b+1) i := by
      unfold f load; simp only [Fin.val_succ]; congr 1; omega
    have hl : f (Fin.last w) = f 0+1 := by simp [f,Nat.add_div_right _ hw]
    have hc (i : Fin w) : f i.castSucc = load w b i := rfl
    simp only [he,hc,hl] at h
    unfold amount at *
    omega

theorem stripe_range (h : a ≤ b) (i : Fin w) :
    (b-a)/w ≤ stripe w a b i ∧ stripe w a b i ≤ (b-a)/w+1 := by
  have hh := Nat.add_div (a := a+i.val) (b := b-a) (Fin.pos i)
  rw [show a+i.val+(b-a) = b+i.val by omega] at hh
  unfold stripe load
  rw [hh,Nat.add_assoc,Nat.add_sub_cancel_left]
  split <;> simp

theorem stripe_even (h : a ≤ b) : Balanced (stripe w a b) :=
  fun i j => (stripe_range h i).2.trans (Nat.succ_le_succ (stripe_range h j).1)

theorem load_even (w b : ℕ) : Balanced (load w b) := by
  have he : stripe w 0 b = load w b := by funext; simp [stripe]
  rw [← he]; exact stripe_even (Nat.zero_le _)

theorem stripe_total (hw : 0 < w) (h : a ≤ b) : amount (stripe w a b) = b-a := by
  have hl : amount (stripe w a b) + amount (load w a) = amount (load w b) := by
    unfold amount
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (load_mono h i)
  rw [load_total hw,load_total hw] at hl
  omega

theorem stripe_join {c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : Fin w) :
    stripe w a b i + stripe w b c i = stripe w a c i := by
  have h₁ : load w a i ≤ load w b i := load_mono hab i
  have h₂ : load w b i ≤ load w c i := load_mono hbc i
  unfold stripe
  omega

theorem uniform_ceiling {v : Heights w} (hv : Balanced v) (hb : amount v ≤ m*w) :
    ∀ j, v j ≤ m := by
  intro j
  by_contra! h
  have h' : (∑ _ : Fin w, m) < amount v := by
    apply sum_lt_sum (fun i _ => by have := hv j i; omega)
    exact ⟨j,mem_univ _,h⟩
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h'
  omega

theorem balanced_range {v : Heights w} (hv : Balanced v) (h : amount v = m) (i : Fin w) :
    m/w ≤ v i ∧ v i ≤ m/w+1 := by
  constructor
  · apply uniform_floor hv _ i
    rw [h]; exact Nat.div_mul_le_self _ _
  · apply uniform_ceiling hv _ i
    rw [h]; exact le_of_lt ((Nat.div_lt_iff_lt_mul (Fin.pos i)).mp (Nat.lt_succ_self _))

def long (v : Heights w) (a : ℕ) := univ.filter (fun i => a < v i)

theorem long_eq {v : Heights w} (hv : Balanced v) (h : amount v = m) :
    m = w*(m/w) + (long v (m/w)).card := by
  have he (i : Fin w) : v i = m/w + if m/w < v i then 1 else 0 := by
    have := balanced_range hv h i
    split <;> omega
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_boole,Nat.cast_id] at hs
  exact h.symm.trans hs

/-- All balanced distributions of a prescribed total are interchangeable
by a fixed permutation of whole columns. -/
theorem relabel {u v : Heights w} (hu : Balanced u) (hv : Balanced v)
    (he : amount u = amount v) : ∃ e : Equiv.Perm (Fin w), ∀ i, u (e i) = v i := by
  let m := amount v
  let S := long u (m/w)
  let T := long v (m/w)
  have hcard : T.card = S.card := Nat.add_left_cancel
    ((long_eq hv (rfl : amount v = m)).symm.trans (long_eq hu he))
  have hpos := Push.card_fiber S T hcard
  have hf : 0 < (univ.filter (fun e : Row w => Push.rowSet e S = T)).card := by
    rw [hpos]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  obtain ⟨e,hh⟩ := card_pos.mp hf
  have he' := (mem_filter.mp hh).2
  refine ⟨e,?_⟩
  intro i
  have hj : e i ∈ S ↔ i ∈ T := by rw [← he']; simp [Push.rowSet]
  have ha := balanced_range hu he (e i)
  have hb := balanced_range hv (rfl : amount v = m) i
  simp only [S,T,long,mem_filter,mem_univ,true_and] at hj
  change m/w ≤ u (e i) ∧ u (e i) ≤ m/w+1 at ha
  unfold m at ha hb hj
  omega

theorem grouped_load (hk : 0 < k) (i : Fin q) (a : ℕ) :
    ∑ j : Fin k, load (k*q) a (finProdFinEquiv (j,i)) = load q a i := by
  have he (j : Fin k) : load (k*q) a (finProdFinEquiv (j,i)) = load k (load q a i) j := by
    unfold load
    change (a+(i.val+q*j.val))/(k*q) = _
    rw [← add_assoc,mul_comm k q,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Fin.pos i)]
  simp_rw [he]
  exact load_total hk _

theorem grouped_stripe (hk : 0 < k) (i : Fin q) (h : a ≤ b) :
    ∑ j : Fin k, stripe (k*q) a b (finProdFinEquiv (j,i)) = stripe q a b i := by
  apply Nat.add_right_cancel (m := load q a i)
  conv_lhs => rhs; rw [← grouped_load hk]
  rw [← sum_add_distrib]
  have he (j : Fin k) : stripe (k*q) a b (finProdFinEquiv (j,i)) +
      load (k*q) a (finProdFinEquiv (j,i)) = load (k*q) b (finProdFinEquiv (j,i)) :=
    Nat.sub_add_cancel (load_mono h _)
  simp_rw [he]
  rw [grouped_load hk]
  exact (Nat.sub_add_cancel (load_mono h i)).symm

end
end AKS701.Circuit
