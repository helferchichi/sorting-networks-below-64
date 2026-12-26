import AKS701.LawRates

/-! Integer certificate verifier for the ordering inequality.
Every inequality checked by code below is a comparison of natural
numbers. Its soundness applies to *all reals* in each closed cell. -/
namespace AKS701.Law.PolarCheck
open Real
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def M : ℕ := 8192
def Q := M*M
def xx (i : ℕ) := i*(M-i)
def aa (i : ℕ) := i*(M+i)
def bb (i : ℕ) := (M-i)*(2*M-i)
structure Row where
  j : ℕ
  u : ℕ
  v : ℕ

def ok (i : ℕ) (r : Row) : Bool :=
  2*r.j ≤ M && aa r.j^11*Q^5 ≤ r.u^16 && bb i^11*Q^5 ≤ r.v^16 &&
  10000*(r.u*(8*Q^2 - xx i*aa i)+r.v*(8*Q^2-xx i*bb r.j)) ≤
    2*8285*Q^2*(8*Q-xx r.j)
def run (i : ℕ) : List Row → Bool
  | [] => M ≤ 2*i
  | r :: l => ok i r && run r.j l

noncomputable section
def F (x : ℝ) := x^((11:ℝ)/16)
def a (x : ℝ) := x*(1+x)
def b (x : ℝ) := (1-x)*(2-x)
def cut (i : ℕ) := (i:ℝ)/M
def cell (p : ℝ) := F (a p)*(1-X p*a p/8)+F (b p)*(1-X p*b p/8) ≤ 2*φ₀*(1-X p/8)
variable {x y p : ℝ} {i j u : ℕ} {r : Row}

theorem mp : 0 < (M:ℝ) := by norm_num [M]
theorem qp : 0 < (Q:ℝ) := by norm_num [Q,M]
theorem cut_nn (i : ℕ) : 0 ≤ cut i := div_nonneg (Nat.cast_nonneg _) mp.le
theorem cut_le (hi : 2*i ≤ M) : cut i ≤ 1/2 := by
  rw [cut,div_le_iff₀ mp]; linarith [show 2*(i:ℝ) ≤ M by exact_mod_cast hi]

theorem at_cut (hi : 2*i ≤ M) :
    X (cut i) = (xx i:ℝ)/Q ∧ a (cut i) = (aa i:ℝ)/Q ∧ b (cut i) = (bb i:ℝ)/Q := by
  unfold X a b cut xx aa bb Q
  rw [Nat.cast_mul,Nat.cast_sub (by omega : i ≤ M)]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (by omega : i ≤ M),Nat.cast_sub (by omega : i ≤ 2*M),Nat.cast_ofNat]
  have := mp
  constructor
  · field_simp
  constructor <;> field_simp

theorem x_mono (h : x ≤ y) (hu : y ≤ 1/2) : X x ≤ X y := by
  unfold X; nlinarith
theorem a_mono (hl : 0 ≤ x) (h : x ≤ y) : a x ≤ a y := by unfold a; nlinarith
theorem b_anti (h : x ≤ y) (hu : y ≤ 1/2) : b y ≤ b x := by unfold b; nlinarith

theorem root (hx : 0 ≤ x) (hx' : x ≤ (i:ℝ)/Q) (h : i^11*Q^5 ≤ u^16) : F x ≤ (u:ℝ)/Q := by
  have hq := qp
  apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity)
  rw [F,← rpow_mul_natCast hx,show ((11:ℝ)/16)*↑(16:ℕ) = ↑(11:ℕ) by norm_num,rpow_natCast]
  apply (pow_le_pow_left₀ hx hx' 11).trans
  rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have hr : (i:ℝ)^11*(Q:ℝ)^5 ≤ (u:ℝ)^16 := by exact_mod_cast h
  rw [show (Q:ℝ)^16 = (Q:ℝ)^5*Q^11 by ring,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (by positivity)

theorem factor_bound {x y s : ℝ} {i j k : ℕ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hi : (i:ℝ)/Q ≤ x) (hj : (j:ℝ)/Q ≤ y) (hk : s ≤ (k:ℝ)/Q) (hn : 0 ≤ 1-x*y/8) :
    s*(1-x*y/8) ≤ (k:ℝ)*(↑(8*Q^2-i*j:ℕ))/(8*(Q:ℝ)^3) := by
  have hq := qp
  have hm := mul_le_mul hi hj (by positivity) hx
  rw [div_mul_div_comm,div_le_iff₀ (by positivity)] at hm
  have hw : (8:ℝ)*Q^2-i*j ≤ ↑(8*Q^2-i*j:ℕ) := by
    have hh : (8:ℝ)*Q^2 ≤ (↑(8*Q^2-i*j:ℕ):ℝ) + (i:ℝ)*j := by
      exact_mod_cast (by omega : 8*Q^2 ≤ 8*Q^2-i*j+i*j)
    linarith
  apply (mul_le_mul_of_nonneg_right hk hn).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hw' : (1-x*y/8)*(8*(Q:ℝ)^2) ≤ ↑(8*Q^2-i*j:ℕ) := by linarith
  linarith [mul_le_mul_of_nonneg_left hw' (by positivity : (0:ℝ) ≤ k*(Q:ℝ))]

theorem row_sound (hok : ok i r = true) (hl : cut i ≤ p) (hu : p ≤ cut r.j) : cell p := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hj,hu'⟩,hv'⟩,hc⟩ := hok
  have hp := (cut_nn i).trans hl
  have hy := cut_le hj
  have hp' := hu.trans hy
  have hi : 2*i ≤ M := by
    have h' : (i:ℝ) ≤ r.j := (div_le_div_iff_of_pos_right mp).mp (hl.trans hu)
    have : i ≤ r.j := by exact_mod_cast h'
    omega
  obtain ⟨ix,ia,ib⟩ := at_cut hi
  obtain ⟨jx,ja,jb⟩ := at_cut hj
  have hx : 0 ≤ X p := mul_nonneg hp (by linarith)
  have ha : 0 ≤ a p := by unfold a; positivity
  have hb : 0 ≤ b p := mul_nonneg (by linarith) (by linarith)
  have h₁ := root ha ((a_mono hp hu).trans_eq ja) hu'
  have h₂ := root hb ((b_anti hl hp').trans_eq ib) hv'
  have hm := ix.ge.trans (x_mono hl hp')
  have hpx : X p ≤ 1 := (show valid p from ⟨hp,by linarith⟩).X_le
  have hpa : a p ≤ 2 := by unfold a; nlinarith
  have hpb : b p ≤ 2 := by unfold b; nlinarith
  have h₃ := factor_bound hx ha hm (ia.ge.trans (a_mono (cut_nn _) hl)) h₁
    (by nlinarith [mul_le_mul hpx hpa ha (by norm_num : (0:ℝ) ≤ 1)])
  have h₄ := factor_bound hx hb hm (jb.ge.trans (b_anti hu hy)) h₂
    (by nlinarith [mul_le_mul hpx hpb hb (by norm_num : (0:ℝ) ≤ 1)])
  apply (add_le_add h₃ h₄).trans
  have hq := qp
  have hx' : (xx r.j:ℝ) ≤ Q := (div_le_one hq).mp
    (jx.ge.trans ((show valid (cut r.j) from ⟨cut_nn _,by linarith⟩).X_le))
  have hx'' : xx r.j ≤ 8*Q := Nat.le_trans (by exact_mod_cast hx' : xx r.j ≤ Q) (by omega)
  have he : (10000:ℝ)*(r.u*(↑(8*Q^2-xx i*aa i:ℕ):ℝ)+r.v*(↑(8*Q^2-xx i*bb r.j:ℕ):ℝ)) ≤
      2*8285*(Q:ℝ)^2*(↑(8*Q-xx r.j:ℕ):ℝ) := by exact_mod_cast hc
  rw [Nat.cast_sub hx'',Nat.cast_mul,Nat.cast_ofNat] at he
  have hn := (x_mono hu hy).trans_eq jx
  rw [le_div_iff₀ hq] at hn
  rw [← add_div,div_le_iff₀ (by positivity),φ₀]
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (Q:ℝ))]

theorem sound {l : List Row} (h : run i l = true) (hl : cut i < p) (hu : p ≤ 1/2) : cell p := by
  induction l generalizing i with
  | nil =>
    simp only [run,decide_eq_true_eq] at h
    have he : (1:ℝ)/2 ≤ cut i := by
      rw [cut,le_div_iff₀ mp]; linarith [show (M:ℝ) ≤ 2*i by exact_mod_cast h]
    linarith
  | cons r l ih =>
    rw [run,Bool.and_eq_true] at h
    rcases le_or_gt p (cut r.j) with h₁|h₁
    · exact row_sound h.1 hl.le h₁
    · exact ih h.2 h₁

theorem from_cell (hp : valid p) (hc : cell p) : P (sqLo p)+P (sqHi p) ≤ 2*φ₀*P p := by
  have ha : X (sqLo p) = X p*a p := by unfold X sqLo a; ring
  have hb : X (sqHi p) = X p*b p := by unfold X sqHi b; ring
  have h₁ : 0 ≤ a p := mul_nonneg hp.1 (by linarith [hp.1])
  have h₂ : 0 ≤ b p := mul_nonneg hp.flip.1 (by linarith [hp.2])
  unfold cell F at hc
  rw [P,P,P,ha,hb,mul_rpow hp.X_nn h₁,mul_rpow hp.X_nn h₂]
  linarith [mul_le_mul_of_nonneg_left hc (rpow_nonneg hp.X_nn ((11:ℝ)/16))]

theorem all {l : List Row} (h : run 0 l = true) : OrderingTest φ₀ := by
  have small {x : ℝ} (hx : valid x) (hu : x ≤ 1/2) : P (sqLo x)+P (sqHi x) ≤ 2*φ₀*P x := by
    rcases hx.1.eq_or_lt with hz|hz
    · subst x; simp [P,X,sqLo,sqHi,Real.zero_rpow (by norm_num : (11:ℝ)/16 ≠ 0)]
    exact from_cell hx (sound h (by simpa [cut] using hz) hu)
  intro p hp
  rcases le_total p (1/2) with h₁|h₁
  · exact small hp h₁
  have ht := small hp.flip (by linarith)
  have he (p : ℝ) : P (1-p) = P p := by
    rw [P,P,show X (1-p) = X p by unfold X; ring]
  rw [show sqLo (1-p) = 1-sqHi p by unfold sqLo sqHi; ring,
    show sqHi (1-p) = 1-sqLo p by unfold sqLo sqHi; ring,he,he,he,add_comm] at ht
  exact ht

end
end AKS701.Law.PolarCheck
