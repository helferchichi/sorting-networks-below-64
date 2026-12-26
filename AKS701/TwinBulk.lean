import AKS701.TwinRate
import AKS701.Fixed

/-!
# Density-sensitive bulk discrepancy for two separate shuffles

Midpoint anchoring applies in each strip. The variance p(1-p) rather
than 1/4 pays for the bias charged to shared cuts. No distribution
of the input ranks is assumed.
-/
namespace AKS701
open Finset Real
noncomputable section
set_option maxHeartbeats 1300000

namespace Walk

def varCost (p : ℝ) := 0.000073*p*(1-p)

theorem var_nonneg {p : ℝ} (h : Prob p) : 0 ≤ varCost p :=
  mul_nonneg (mul_nonneg (by norm_num) h.1) (sub_nonneg.mpr h.2)

theorem tiny_exp {t z : ℝ} (ht : |t| = 0.012) (hz : |z| ≤ 1) :
    exp (t*z) ≤ 1 + t*z + 0.000073*z^2 := by
  have ha : |t*z| ≤ 0.012 := by
    rw [abs_mul,ht]; linarith
  have h := ExpBounds.exp_le_tup (t*z) (by linarith) 3 (by decide)
  simp only [ExpBounds.tup, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.succ_eq_add_one] at h
  norm_num at h
  have hh : (t*z)^2 = 0.012^2*z^2 := by rw [mul_pow,← sq_abs t,ht]
  have hhh : |t*z|^3 ≤ 0.012*(t*z)^2 := by
    rw [pow_succ,sq_abs,mul_comm 0.012]; exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  rw [hh] at h hhh
  rw [abs_mul] at hhh
  linarith [sq_nonneg z]

variable {p t : ℝ}

theorem var_mgf (hp : Prob p) (ht : |t| = 0.012) (x : ℝ) :
    (1-p)*exp (t*(x+0-p)) + p*exp (t*(x+1-p)) ≤ exp (varCost p)*exp (t*x) := by
  have h₀ := tiny_exp (z := -p) ht (by rw [abs_le]; constructor <;> linarith [hp.1,hp.2])
  have h₁ := tiny_exp (z := 1-p) ht (by rw [abs_le]; constructor <;> linarith [hp.1,hp.2])
  have h : (1-p)*exp (t*(-p)) + p*exp (t*(1-p)) ≤ exp (varCost p) := by
    apply le_trans _ (add_one_le_exp _)
    unfold varCost
    linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left h₁ hp.1]
  rw [show t*(x+0-p) = t*(-p)+t*x by ring,show t*(x+1-p) = t*(1-p)+t*x by ring,
    exp_add,exp_add (t*(1-p)),← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right h (exp_pos _).le

theorem var_center (hp : Prob p) (ht : |t| = 0.012) (n : ℕ) :
    E p p n (symExp t) ≤ 2*exp (n*varCost p) := by
  induction n with
  | zero => norm_num [E,symExp]
  | succ n ih =>
    have hs (x : ℝ) (_ : 0 ≤ x) : T p p (symExp t) x ≤ exp (varCost p)*symExp t x := by
      unfold T move
      apply (add_le_add (mul_le_mul_of_nonneg_left (reflect t (x+0-p)) (sub_nonneg.mpr hp.2))
        (mul_le_mul_of_nonneg_left (reflect t (x+1-p)) hp.1)).trans
      have h := var_mgf hp (t := -t) (by rw [abs_neg,ht]) x
      unfold symExp
      linarith [var_mgf hp ht x]
    rw [E]
    apply (mono (n := n) hp hs).trans
    rw [scale,Nat.cast_succ,add_mul,one_mul,exp_add]
    linarith [mul_le_mul_of_nonneg_left ih (exp_pos (varCost p)).le]

theorem var_peak (hp : Prob p) (ht : |t| = 0.012) (n : ℕ) :
    E p p n (fun x => E (1-p) (1-p) n (fun y => exp (t*max x y))) ≤
    exp (1.39 + n*varCost p) := by
  have hp' : Prob (1-p) := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  have eq : varCost (1-p) = varCost p := by unfold varCost; ring
  have hh := var_center hp' ht n
  rw [eq] at hh
  have h (x : ℝ) (_ : 0 ≤ x) :
      E (1-p) (1-p) n (fun y => exp (t*max x y)) ≤
      (1:ℝ)*symExp t x + 0*symExp t x + 2*exp (n*varCost p) := by
    have hh' (y : ℝ) (_ : 0 ≤ y) : exp (t*max x y) ≤
        1*symExp t y + 0*symExp t y + symExp t x := by
      unfold symExp
      rcases le_total y x with hy|hy
      · rw [max_eq_left hy]; linarith [exp_pos (t*y),exp_pos (-t*x),exp_pos (-t*y)]
      · rw [max_eq_right hy]; linarith [exp_pos (t*x),exp_pos (-t*x),exp_pos (-t*y)]
    apply (mono (a := 1-p) (n := n) hp' hh').trans
    rw [lin _ _ _ _ _ _ (symExp t) (symExp t)]
    linarith
  apply (mono (a := p) (n := n) hp h).trans
  rw [lin _ _ _ _ _ _ (symExp t) (symExp t),exp_add]
  linarith [var_center hp ht n,
    mul_le_mul_of_nonneg_right TwinRate.boundFour (exp_pos (n*varCost p)).le]

end Walk

namespace Shuffle
open Walk

variable {R : Type} [Fintype R] {q w k m n : ℕ}

def risk (m n : ℕ) (f : List R → List R → ℝ) := sample m (fun xs => sample n (f xs))

theorem risk_mono {f g : List R → List R → ℝ}
    (h : ∀ xs ys, xs.length = m → ys.length = n → f xs ys ≤ g xs ys) :
    risk m n f ≤ risk m n g :=
  sample.mono fun xs hx => sample.mono fun ys hy => h xs ys hx hy

theorem risk_add (m n : ℕ) (f g : List R → List R → ℝ) :
    risk m n (fun xs ys => f xs ys + g xs ys) = risk m n f + risk m n g := by
  simp only [risk,sample.add]

theorem risk_sum {ι : Type} (m n : ℕ) (s : Finset ι) (f : ι → List R → List R → ℝ) :
    risk m n (fun xs ys => ∑ i ∈ s, f i xs ys) = ∑ i ∈ s, risk m n (f i) := by
  unfold risk
  simp_rw [sample.sum n s (fun i ys => f i _ ys)]
  exact sample.sum m s _

theorem risk_product (m n : ℕ) (f g : List R → ℝ) :
    risk m n (fun xs ys => f xs * g ys) = sample m f * sample n g := by
  simp only [risk,sample.mul]
  rw [mul_comm,← sample.mul]
  exact sample.congr fun _ _ => mul_comm _ _

theorem joint_markov [Nonempty R] {P : List R → List R → Prop}
    (X Y : List R → ℝ) {t D C A B : ℝ} (ht : 0 ≤ t)
    (h : ∀ xs ys, xs.length = m → ys.length = n → ¬ P xs ys → D*q ≤ X xs + Y ys)
    (hx : sample m (fun xs => exp (t*X xs)) ≤ exp A ^ q)
    (hy : sample n (fun ys => exp (t*Y ys)) ≤ exp B ^ q)
    (hg : A+B+C ≤ t*D) :
    risk m n (fun xs ys => bad (P xs ys)) ≤ exp (-(q:ℝ)*C) := by
  have hm : risk m n (fun xs ys => bad (P xs ys)) ≤
      risk m n (fun xs ys => exp (-(t*(D*q))) * (exp (t*X xs)*exp (t*Y ys))) := by
    apply risk_mono
    intro xs ys hxs hys
    rw [← exp_add,← exp_add]
    unfold bad
    split
    · exact (exp_pos _).le
    · rename_i hn
      apply one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left (h xs ys hxs hys hn) ht]
  apply hm.trans
  rw [show risk m n (fun xs ys => exp (-(t*(D*q))) * (exp (t*X xs)*exp (t*Y ys))) =
      exp (-(t*(D*q))) * risk m n (fun xs ys => exp (t*X xs)*exp (t*Y ys)) by
        simp only [risk,sample.mul]]
  rw [risk_product m n (fun xs => exp (t*X xs)) (fun ys => exp (t*Y ys))]
  have hpos : 0 ≤ sample n (fun ys => exp (t*Y ys)) := by
    rw [← sample.const (R := R) n 0]
    exact sample.mono fun _ _ => (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy hpos (by positivity)) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) q)]

def weighted (p : ℝ) := 1149-658*max p (1-p)

def twinBulk (L : Layout q (2*q) 2) (xs ys : List (Row (2*q))) (S : Test (2*q)) :=
  ∀ r s, count L xs r S + count L ys s S ≤
    density S * (marks L xs r + marks L ys s) + weighted (density S)*q

def twinWide (L : Layout q (2*q) 2) (xs ys : List (Row (2*q))) :=
  ∀ S, twinBulk L xs ys S

def peaksBoth (L : Layout q w k) (S : Test w) (n : ℕ) (xs : List (Row w)) :=
  ∑ i, both L S (xs.take n) (xs.drop n) i

theorem peaksBoth_mgf (L : Layout q w k) (S : Test w) (hw : 0 < w) (n : ℕ) :
    sample (n+n) (fun zs => exp (0.012*peaksBoth L S n zs)) ≤
      exp (1.39 + ((n*k:ℕ):ℝ)*varCost (density S)) ^ q := by
  let t : ℝ := 0.012
  have ht : 0 ≤ t := by norm_num [t]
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
  rw [sample.append]
  have he : sample n (fun xs => sample n (fun ys => exp (0.012*peaksBoth L S n (xs++ys)))) =
      sample n (fun xs => sample n (fun ys => ∏ i, exp (t*both L S xs ys i))) := by
    apply sample.congr
    intro xs hx
    apply sample.congr
    intro ys _
    rw [peaksBoth,← hx,List.take_left,List.drop_left,mul_sum,Real.exp_sum]
  rw [he,sample.commute n n (fun xs ys => ∏ i, exp (t*both L S xs ys i))]
  apply (sample.mono hh).trans
  apply (product_const L S (density S) n hg).trans
  apply pow_le_pow_left₀ (Walk.nonneg (prob S) hg.pos) _ q
  unfold g
  rw [complement S hw]
  exact var_peak (prob S) (t := t) (by norm_num [t]) (n*k)

theorem weighted_gap {p : ℝ} (hp : Prob p) (hs : m+n ≤ 2^17) :
    (1.39 + ((m*2:ℕ):ℝ)*varCost p) + (1.39 + ((n*2:ℕ):ℝ)*varCost p) +
      (1.39+0.07) ≤ 0.012*weighted p := by
  have ha : ((m*2:ℕ):ℝ) + ((n*2:ℕ):ℝ) ≤ 262144 := by
    exact_mod_cast (show m*2+n*2 ≤ 262144 by omega)
  have hh := mul_le_mul_of_nonneg_right ha (var_nonneg hp)
  unfold weighted
  apply le_trans (b := 1.39*3+0.07+262144*varCost p) (by linarith)
  unfold varCost
  rcases le_total p (1-p) with h|h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (p-0.2937)]
  · rw [max_eq_left h]; nlinarith [sq_nonneg (p-0.7063)]

theorem twin_bulk_fixed (L : Layout q (2*q) 2) (S : Test (2*q)) (hq : 35 ≤ q)
    (hs : m+n ≤ 2^17) :
    risk (m+m) (n+n) (fun xs ys => bad (twinBulk L xs ys S)) ≤ exp (-(q:ℝ)*(1.39+0.07)) := by
  have hw : 0 < 2*q := by omega
  refine joint_markov (peaksBoth L S m) (peaksBoth L S n) (D := weighted (density S))
    (by norm_num : (0:ℝ) ≤ 0.012) ?_ (peaksBoth_mgf L S hw m) (peaksBoth_mgf L S hw n)
    (weighted_gap (prob S) hs)
  intro xs ys _ _ h
  unfold twinBulk at h
  push Not at h
  obtain ⟨r,s,hr⟩ := h
  have hx := bulk_witness L S hw (xs.take m) (xs.drop m) r
  have hy := bulk_witness L S hw (ys.take n) (ys.drop n) s
  rw [List.take_append_drop] at hx hy
  unfold peaksBoth
  linarith

theorem twin_bulk_fail (L : Layout q (2*q) 2) (hq : 35 ≤ q) (hs : m+n ≤ 2^17) :
    risk (m+m) (n+n) (fun xs ys => bad (twinWide L xs ys)) ≤ exp (-2.45) := by
  have hu (xs ys : List (Row (2*q))) (_ : xs.length = m+m) (_ : ys.length = n+n) :
      bad (twinWide L xs ys) ≤ ∑ S : Test (2*q), bad (twinBulk L xs ys S) := by
    simpa only [twinWide,mem_univ,forall_true_left] using bad_union univ (twinBulk L xs ys)
  apply (risk_mono hu).trans
  rw [risk_sum (m+m) (n+n) univ (fun S xs ys => bad (twinBulk L xs ys S))]
  apply (sum_le_sum (fun S _ => twin_bulk_fixed L S hq hs)).trans
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    TwinRate.boundFour q) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  exact exp_le_exp.mpr (by linarith [show (35:ℝ) ≤ q by exact_mod_cast hq])

end Shuffle
end
end AKS701
