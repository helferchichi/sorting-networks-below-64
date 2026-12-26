import AKS701.Fringe

/-! Bulk error: split at a whole row boundary. Complement and reverse the
first half; retain its dependence within pairs. Count all destination sets
but do not count input words, since the peak already optimizes over them. -/

namespace AKS701.Shuffle
open Finset Walk Real
open scoped BigOperators
noncomputable section
variable {w q k n : ℕ} {t D : ℝ}

def bulkFactor (m : ℕ) (t : ℝ) := 4*exp (m*t^2/8)-2

theorem two_sides (L : Layout q w k) (S : Test w) (hw : 0 < w) (n : ℕ)
    (ht : 0 ≤ t) :
    sample n (fun xs => sample n (fun ys => ∏ i, exp (t*both L S xs ys i))) ≤
      bulkFactor (n*k) t ^ q := by
  let f (x y : ℝ) := exp (t*max x y)
  let g (x : ℝ) := E (density Sᶜ) (density Sᶜ) (n*k) (f x)
  have hf (x : ℝ) : Good (f x) := (Good.exponential ht).floor x
  have hf' (y : ℝ) : Good (fun x => f x y) := by
    simpa only [f,max_comm y] using (Good.exponential ht).floor y
  have hg : Good g := Good.frame (F := f) hf' (prob Sᶜ) _ _
  have hh (ys : List (Row w)) (_ : ys.length = n) :
      sample n (fun xs => ∏ i, exp (t*both L S xs ys i)) ≤
        ∏ i, g (peak S (density S) (word L ys i)) := by
    let a (i : Fin q) := peak S (density S) (word L ys i)
    let u (xs : List (Row w)) :=
      ∏ i, f (a i) (peak Sᶜ (density Sᶜ) (word L.flip xs i))
    change sample n (fun xs => u xs.reverse) ≤ _
    rw [sample.reverse]
    exact product L.flip Sᶜ (density Sᶜ) n (f := fun i => f (a i)) (fun i => hf _)
  rw [sample.commute n n (fun xs ys => ∏ i, exp (t*both L S xs ys i))]
  apply (sample.mono hh).trans
  apply (product_const L S (density S) n hg).trans
  apply pow_le_pow_left₀ (Walk.nonneg (prob S) hg.pos) _ q
  unfold g
  rw [complement S hw]
  exact Walk.bulk (prob S) t (n*k)

theorem bulk_fixed (L : Layout q w k) (S : Test w) (hw : 0 < w)
    (n : ℕ) (D : ℝ) (ht : 0 ≤ t) :
    sample (n+n) (fun zs => bad (Bulk L D zs S)) ≤
      exp (-(t*(D*q))) * bulkFactor (n*k) t ^ q := by
  let X (zs : List (Row w)) := both L S (zs.take n) (zs.drop n)
  have h (zs : List (Row w)) (_ : zs.length = n+n) (hb : ¬ Bulk L D zs S) :
      D*q ≤ ∑ i, X zs i := by
    unfold Bulk at hb
    push Not at hb
    obtain ⟨r,hr⟩ := hb
    have hh := bulk_witness L S hw (zs.take n) (zs.drop n) r
    rw [List.take_append_drop] at hh
    unfold X
    linarith
  apply (markov _ _ X t D ht h).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [sample.append]
  apply le_trans _ (two_sides L S hw n ht)
  apply le_of_eq
  apply sample.congr
  intro xs hx
  apply sample.congr
  intro ys _
  unfold X
  rw [← hx,List.take_left,List.drop_left]

def Wide (L : Layout q w k) (D : ℝ) (xs : List (Row w)) := ∀ S, Bulk L D xs S

theorem bulk_fail (L : Layout q w k) (hw : 0 < w) (n : ℕ)
    (ht : 0 ≤ t) {D l : ℝ} (h : (2:ℝ)^k * bulkFactor (n*k) t ≤ exp (D*t-l)) :
    sample (n+n) (fun zs => bad (Wide L D zs)) ≤ exp (-l*q) := by
  have hu (zs : List (Row w)) (_ : zs.length = n+n) :
      bad (Wide L D zs) ≤ ∑ S : Test w, bad (Bulk L D zs S) := by
    simpa only [Wide,mem_univ,forall_true_left] using bad_union univ (Bulk L D zs)
  apply (sample.mono hu).trans
  rw [sample.sum (n+n) univ (fun S zs => bad (Bulk L D zs S))]
  apply (sum_le_sum (fun S _ => bulk_fixed L S hw n D ht)).trans
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,L.width,pow_mul]
  rw [mul_left_comm,← mul_pow]
  have hp : 0 ≤ bulkFactor (n*k) t := by
    have h1 : 1 ≤ exp (((n*k:ℕ):ℝ)*t^2/8) := one_le_exp_iff.mpr (by positivity)
    unfold bulkFactor
    linarith
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h q) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (by congr 1; ring)

theorem ordinary_bulk (L : Layout q (2*q) 2) (hq : 70 ≤ q) (hn : n ≤ 2^17) :
    sample (n+n) (fun zs => bad (Wide L 604 zs)) ≤ exp (-3.15) := by
  have hq' : (70:ℝ) ≤ q := by exact_mod_cast hq
  apply le_trans (b := exp (-0.045*q)) _ (exp_le_exp.mpr (by linarith))
  apply bulk_fail L (by omega) n (by norm_num : (0:ℝ) ≤ 0.0088)
  have hn' : (n:ℝ) ≤ 2^17 := by exact_mod_cast hn
  have he : exp (((n*2:ℕ):ℝ)*0.0088^2/8) ≤ exp (2^19*0.0088^2/16) :=
    exp_le_exp.mpr (by push_cast; linarith)
  unfold bulkFactor
  linarith [Numeric.ordinary]

theorem root_bulk (hq : 0 < q) :
    sample (2^23+2^23) (fun zs => bad (Wide (plain q) 2920 zs)) ≤ exp (-0.01*q) := by
  apply bulk_fail _ hq _ (by norm_num : (0:ℝ) ≤ 5/4096)
  unfold bulkFactor
  norm_num at *
  have h := Numeric.root
  norm_num at h
  exact h

end
end AKS701.Shuffle
