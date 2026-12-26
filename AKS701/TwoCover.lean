import AKS701.TwoData
import AKS701.TwoCorner
import AKS701.TwoEdge

/-! Exact coverage including faces. The affine memory boxes may be
larger than the true feasible set. The price tags are lower bounds
throughout each closed cell. -/
namespace AKS701.Law.Two.Cert
open AKS701.Law.Cert (v M Q v_nn qp mix_coeff)
set_option maxHeartbeats 3700000
set_option maxRecDepth 8500

noncomputable section
def cut (i : ℕ) := v (i*M)

variable {p x d : ℝ} {i j s t : ℕ} {r : Witness} {c : Cover}

theorem cut_mul (i s : ℕ) : cut i*cut s = v (i*s) := by
  unfold cut v
  rw [show Q = M*M by decide]
  push_cast
  have hm : 0 < (M:ℝ) := by norm_num [M]
  field_simp


theorem cut_val (s : ℕ) : cut s = (s:ℝ)/M := by
  unfold cut v
  rw [show Q = M*M by decide]
  push_cast
  have hm : 0 < (M:ℝ) := by norm_num [M]
  field_simp

theorem lower_tags (hk : tags r i s = true) (hi : cut i ≤ p) (hl : cut s ≤ x)
    (hp : 0 < p) (hp' : p ≤ 1/2) :
    v r.left ≤ price (1-p) (p*x) ∧ v r.right ≤ price p (p*x) := by
  simp only [tags,Bool.and_eq_true,decide_eq_true_eq] at hk
  have hq := qp
  have hm : 0 < (M:ℝ) := by norm_num [M]
  have h₁ : v r.left*(2*(1-cut i)+cut i*cut s) ≤ 2*(cut i*cut s) := by
    have hh : (r.left:ℝ)*(2*Q+(i:ℝ)*s) ≤ 2*(Q:ℝ)*i*s+2*(r.left:ℝ)*i*M := by
      exact_mod_cast hk.1.2
    rw [cut_mul]
    unfold cut v; push_cast; field_simp; linarith only [hh]
  have h₂ : v r.right*(2+cut s) ≤ 2*cut s := by
    have hh : (r.right:ℝ)*(2*M+s) ≤ 2*(Q:ℝ)*s := by exact_mod_cast hk.2
    rw [cut_val]
    unfold v; field_simp; linarith only [hh]
  have hc : 0 ≤ cut s := v_nn _
  have hc' : 0 ≤ cut i := v_nn _
  have hx := hc.trans hl
  have hg := mul_le_mul hi hl hc hp.le
  have ha : 0 < 1-p := by linarith
  have hb : 0 ≤ 2-v r.left := by
    by_contra! h
    linarith only [h₁,mul_pos (sub_pos.mpr (show (2:ℝ) < v r.left by linarith))
        (show 0 < 2*(1-cut i)+cut i*cut s by
          linarith [mul_nonneg hc' hc]),hi,hp']
  have hd : 0 ≤ 2-v r.right := by
    by_contra! h
    linarith only [h₂,mul_pos (sub_pos.mpr (show (2:ℝ) < v r.right by linarith))
      (show 0 < 2+cut s by linarith)]
  constructor
  · rw [price,le_div_iff₀ (by positivity)]
    linarith only [h₁,mul_le_mul_of_nonneg_left hi (v_nn r.left),mul_le_mul_of_nonneg_left hg hb]
  · have hr : v r.right*(2+x) ≤ 2*x := by linarith only [h₂,mul_le_mul_of_nonneg_left hl hd]
    rw [price,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hr hp.le]

theorem fraction {l h : ℝ} (hl : 0 ≤ l) (hu : l ≤ h) :
    ∃ a : ℝ, valid a ∧ a*h = l := by
  obtain ⟨a,b,ha,hb,hw,he⟩ := mix_coeff hl hu
  exact ⟨b,⟨hb,by linarith⟩,by linarith⟩

theorem from_pair (hk : atPair r i s = true) {a b : ℝ} (ha : valid a) (hb : valid b) :
    Bound (v r.g) (F r a b) (Z r a b) (cut i) (cut i*cut s) := by
  rw [cut_mul]; exact corner_bound hk ha hb

theorem box_sound (hk : boxOK r i j s t = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : TestAt p (p*x) := by
  simp only [boxOK,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨ht,hr⟩,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hk
  intro l h hl₀ hl₁ hh₀ hh₁
  obtain ⟨a,ha,he⟩ := fraction hl₀ (hl₁.trans
    (by linarith only [cap_upper r.z (p-p*x)] : 16*X (p-p*x)/25 ≤
      16*AKS701.Law.Cert.lineX r.z (p-p*x)/25))
  obtain ⟨b,hb,hf⟩ := fraction hh₀ (hh₁.trans
    (by linarith only [cap_upper r.w (p+p*x)] : 16*X (p+p*x)/25 ≤
      16*AKS701.Law.Cert.lineX r.w (p+p*x)/25))
  have hw := (from_pair h₁ ha hb).box (from_pair h₂ ha hb) (from_pair h₃ ha hb)
    (from_pair h₄ ha hb) (v_nn _) (affineF _ _ _) (affineZ _ _ _) hl hu hi hj
  simp only [Bound,F,Z,memL,memR,he,hf] at hw
  have hq := lower_tags ht hi hl hp hp'
  refine ⟨debit r l h,add_le_add (mul_le_mul_of_nonneg_right hq.1 hl₀)
    (mul_le_mul_of_nonneg_right hq.2 hh₀),?_⟩
  exact finish hw hs hp (by linarith) (ok_g hr) (by linarith only [upper hr hs])

theorem cover_sound (hk : run i j s t c = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : TestAt p (p*x) := by
  induction c generalizing i j s t with
  | leaf r => exact box_sound hk hi hj hl hu hp hp' hs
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
end AKS701.Law.Two.Cert
