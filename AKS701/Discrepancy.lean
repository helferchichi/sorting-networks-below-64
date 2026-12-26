import AKS701.Fixed

/-!
# Deterministic conversion of all-subset estimates

An output histogram records the number of marked positions in each sorted
destination column. A cut in the real row order allocates an integer prefix
to each column. No assumption about which columns are longer is needed.
-/
namespace AKS701.Shuffle
open Finset
noncomputable section
variable {q w k : ℕ} {D : ℝ}

abbrev Heights (w : ℕ) := Fin w → ℕ
def amount (u : Heights w) : ℕ := ∑ j, u j
def part (u : Heights w) (S : Test w) : ℕ := ∑ j ∈ S, u j
def misses (u v : Heights w) : ℕ := ∑ j, (u j - v j)
def Balanced (u : Heights w) : Prop := ∀ i j, u i ≤ u j + 1
def excessSet (u v : Heights w) : Test w := univ.filter (fun j => v j < u j)

def Profile (L : Layout q w k) (xs : List (Row w)) (u : Heights w) : Prop :=
  ∃ r, ∀ S, count L xs r S = part u S

theorem count_all (L : Layout q w k) (xs : List (Row w)) (r : Fin q → ℕ) :
    count L xs r univ = marks L xs r := by
  have h (l : List (Fin w)) : mass univ l = l.length := by
    induction l with
    | nil => simp
    | cons j l ih => simp [ih,hit,add_comm]
  simp only [count,marks,h]

theorem excess_identity (u v : Heights w) :
    misses u v + part v (excessSet u v) = part u (excessSet u v) := by
  rw [misses,part,part,excessSet,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> omega

theorem duality (u v : Heights w) :
    misses u v + amount v = misses v u + amount u := by
  unfold misses amount
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by omega)

/-- For an interval split as evenly as possible, its discrepancy on an
arbitrary S is at most |S| (w-|S|) / w, hence at most w/4. -/
theorem rounding {v : Heights w} (hv : Balanced v) (hw : 0 < w) (S : Test w) :
    density S * amount v ≤ (part v S:ℝ) + w/4 := by
  have h : S.card * part v Sᶜ ≤ Sᶜ.card * part v S + S.card*Sᶜ.card := by
    have hh (i : Fin w) : part v Sᶜ ≤ Sᶜ.card * v i + Sᶜ.card := by
      simpa only [part,sum_const,nsmul_eq_mul,Nat.mul_add,mul_one] using
        sum_le_sum (s := Sᶜ) (fun j _ => hv j i)
    have hs := sum_le_sum (s := S) (fun i _ => hh i)
    rwa [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hs
  have ht : part v S + part v Sᶜ = amount v := sum_add_sum_compl _ _
  have hc : S.card + Sᶜ.card = w := by simp
  have ht' : (part v S:ℝ) + part v Sᶜ = amount v := by exact_mod_cast ht
  have hc' : (S.card:ℝ) + Sᶜ.card = w := by exact_mod_cast hc
  have h' : (S.card:ℝ) * part v Sᶜ ≤ Sᶜ.card * (part v S:ℝ) + S.card*(Sᶜ.card:ℝ) := by
    exact_mod_cast h
  unfold density
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < w), ← ht', ← hc']
  nlinarith [sq_nonneg ((S.card:ℝ)-Sᶜ.card)]

theorem control {u v : Heights w} {B r : ℝ}
    (h : ∀ S, (part u S:ℝ) ≤ part v S + B + density S * r) :
    (misses u v:ℝ) ≤ B + max 0 r ∧ (misses u v:ℝ) - r ≤ B + max 0 (-r) := by
  let S := excessSet u v
  have hs := h S
  have he : (misses u v:ℝ) + part v S = part u S := by exact_mod_cast excess_identity u v
  rcases le_total 0 r with hr|hr
  · have hh := mul_le_mul_of_nonneg_right (prob S).2 hr
    rw [max_eq_right hr,max_eq_left (neg_nonpos.mpr hr)]
    constructor <;> linarith
  · have hh := mul_nonpos_of_nonneg_of_nonpos (prob S).1 hr
    rw [max_eq_left hr,max_eq_right (neg_nonneg.mpr hr)]
    constructor <;> linarith

/-- Both errors at the same rank/position cut. Swapping the two histograms
gives the high-rank statement without any new random choice. -/
theorem bulk_errors {L : Layout q w k} {xs : List (Row w)} {u v : Heights w}
    (hw : 0 < w) (good : Wide L D xs) (hu : Profile L xs u) (hv : Balanced v) :
    (misses u v:ℝ) ≤ D*q + w/4 + ((amount u - amount v : ℕ):ℝ) ∧
    (misses v u:ℝ) ≤ D*q + w/4 + ((amount v - amount u : ℕ):ℝ) := by
  obtain ⟨r,hr⟩ := hu
  have hall : marks L xs r = amount u := (count_all L xs r).symm.trans (hr univ)
  have h (S : Test w) : (part u S:ℝ) ≤
      part v S + (D*q + w/4) + density S * ((amount u:ℝ)-amount v) := by
    have he := good S r
    rw [hall,hr] at he
    linarith [rounding hv hw S]
  have ⟨h₁,h₂⟩ := control h
  have hd : (misses u v:ℝ) + amount v = misses v u + (amount u:ℝ) := by
    exact_mod_cast duality u v
  have hcast (a b : ℕ) : ((a-b:ℕ):ℝ) = max 0 ((a:ℝ)-b) := by
    rcases le_total a b with hle|hle
    · rw [Nat.sub_eq_zero_of_le hle,Nat.cast_zero,
        max_eq_left (sub_nonpos.mpr (Nat.cast_le.mpr hle))]
    · rw [Nat.cast_sub hle,max_eq_right (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
  rw [hcast,hcast]
  rw [neg_sub] at h₂
  exact ⟨h₁,by linarith⟩

theorem fringe_errors {L : Layout q w k} {xs : List (Row w)} {u v : Heights w}
    (good : Sparse L xs) (hu : Profile L xs u) (hj : (amount u:ℝ) ≤ 732*q)
    (hv : ∀ i, v i < u i → 467 ≤ v i) :
    (misses u v:ℝ) ≤ 0.0049 * amount u := by
  obtain ⟨r,hr⟩ := hu
  have hall : marks L xs r = amount u := (count_all L xs r).symm.trans (hr univ)
  let S := excessSet u v
  have he := good S r (hall.trans_le hj)
  rw [hall,hr] at he
  have hc : 467 * (S.card:ℝ) ≤ part v S := by
    have hh := sum_le_sum (s := S) fun i hi => hv i (mem_filter.mp hi).2
    rw [sum_const,nsmul_eq_mul,mul_comm] at hh
    exact_mod_cast hh
  have hx : (misses u v:ℝ) + part v S = part u S := by exact_mod_cast excess_identity u v
  linarith

end
end AKS701.Shuffle
