import AKS701.FaceData
import AKS701.FaceCorner
import AKS701.FaceEdge

/-!
# Interpolate AFTER the supporting prices have disappeared

The lower and upper faces have different plane witnesses. They can even
use different tangent points and different lower bounds on each fee.
The right endpoint of the upper proof encloses the actual right memory.
At fixed p, d and left memory, both the charge and Score are affine
in the right memory and the fee. Thus we can mix certified scores, even
though it would not be valid to mix the two multipliers in Pt.
-/
namespace AKS701.Law.Two.Sharp.Cert
open AKS701.Law.Cert (v M Q v_nn lineX mix_coeff)
open AKS701.Law.Two.Cert (Witness cut cut_mul cap_upper fraction F Z memL memR
  affineF affineZ lower_tags debit ok_g upper)
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
noncomputable section
variable {p x d l y t' : ℝ} {i j s t : ℕ} {r w : Witness} {c : Cover} {top : Bool}

def Paid (p d l y : ℝ) : Prop := ∃ q, q ≤ charge p d l y ∧ Score p d l y q

theorem Paid.interpolate (lo : Paid p d l 0) (hi : Paid p d l t')
    (hy : 0 ≤ y) (hy' : y ≤ t') : Paid p d l y := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hy hy'
  obtain ⟨q,hq,sq⟩ := lo
  obtain ⟨u,hu,su⟩ := hi
  refine ⟨a*q+b*u,?_,?_⟩
  · unfold charge at *
    have h₁ := mul_le_mul_of_nonneg_left hq ha
    have h₂ := mul_le_mul_of_nonneg_left hu hb
    rw [← he,show b = 1-a by linarith only [hw]]
    rw [show b = 1-a by linarith only [hw]] at h₂
    linarith only [h₁,h₂]
  · unfold Score at *
    have h₁ := mul_le_mul_of_nonneg_left sq ha
    have h₂ := mul_le_mul_of_nonneg_left su hb
    rw [← he,show b = 1-a by linarith only [hw]]
    rw [show b = 1-a by linarith only [hw]] at h₂
    linarith only [h₁,h₂]

theorem from_pair (hk : atPair r top i s = true) {a : ℝ} (ha : valid a) :
    Bound (v r.g) (F r a (side top)) (Z r a (side top)) (cut i) (cut i*cut s) := by
  rw [cut_mul]; exact rim_bound hk ha

theorem side_bound (hk : sideOK r top i j s t = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x))
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ 16*X (p-p*x)/25) :
    Paid p (p*x) l (side top * (16*lineX r.w (p+p*x)/25)) := by
  simp only [sideOK,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨ht,hr⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hk
  obtain ⟨a,ha,he⟩ := fraction hl₀ (hl₁.trans
    (by linarith only [cap_upper r.z (p-p*x)] : 16*X (p-p*x)/25 ≤
      16*lineX r.z (p-p*x)/25))
  have hw := (from_pair h₁ ha).box (from_pair h₂ ha) (from_pair h₃ ha)
    (from_pair h₄ ha) (v_nn _) (affineF _ _ _) (affineZ _ _ _) hl hu hi hj
  simp only [Bound,F,Z,memL,memR,he] at hw
  have hq := lower_tags ht hi hl hp hp'
  have hnn := hs.high.X_nn.trans (cap_upper r.w (p+p*x))
  have hb : 0 ≤ side top := by cases top <;> norm_num [side]
  have hc : 0 ≤ side top * (16*lineX r.w (p+p*x)/25) := by positivity
  refine ⟨debit r l _,add_le_add (mul_le_mul_of_nonneg_right hq.1 hl₀)
    (mul_le_mul_of_nonneg_right hq.2 hc),?_⟩
  exact finish hw hs hp (by linarith) (ok_g hr) (by linarith only [upper hr hs])

theorem box_sound (hk : sideOK r false i j s t = true) (hk' : sideOK w true i j s t = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : TestAt p (p*x) := by
  intro l y hl₀ hl₁ hy hy'
  have hlo := side_bound hk hi hj hl hu hp hp' hs hl₀ hl₁
  have hhi := side_bound hk' hi hj hl hu hp hp' hs hl₀ hl₁
  simp only [side,Bool.false_eq_true,if_false,zero_mul] at hlo
  simp only [side,if_true,one_mul] at hhi
  exact hlo.interpolate hhi hy (hy'.trans (by linarith only [cap_upper w.w (p+p*x)]))

theorem cover_sound (hk : run i j s t c = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : TestAt p (p*x) := by
  induction c generalizing i j s t with
  | leaf r =>
    rw [run,Bool.and_eq_true] at hk
    exact box_sound hk.1 hk.2 hi hj hl hu hp hp' hs
  | pair r w =>
    rw [run,Bool.and_eq_true] at hk
    exact box_sound hk.1 hk.2 hi hj hl hu hp hp' hs
  | vert m l r left right =>
    rw [run,Bool.and_eq_true] at hk
    rcases le_total p (cut m) with h|h
    · exact left hk.1 hi h hl hu
    · exact right hk.2 h hj hl hu
  | horiz m l r left right =>
    rw [run,Bool.and_eq_true] at hk
    rcases le_total x (cut m) with h|h
    · exact left hk.1 hi hj hl h
    · exact right hk.2 hi hj h hu

theorem all (hk : run 1048576 2251799813685248 0 M c = true) : Test := by
  apply compression
  intro p d hp hp' hs
  let t := d/p
  have ht : valid t := ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2.1⟩
  have he : p*t = d := mul_div_cancel₀ _ hp.ne'
  rw [← he] at hs ⊢
  rcases le_total p (1/4294967296) with h|h
  · exact edge ht hp h
  exact cover_sound hk ((by norm_num [cut,M,Q,v] : cut 1048576 = 1/4294967296).le.trans h)
    (hp'.trans_eq (by norm_num [cut,M,Q,v]))
    ((by norm_num [cut,M,Q,v] : cut 0 = 0).le.trans ht.1)
    (ht.2.trans_eq (by norm_num [cut,M,Q,v])) hp hp' hs

theorem compression_test : Test := all checked

end
end AKS701.Law.Two.Sharp.Cert
