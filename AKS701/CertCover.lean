import AKS701.CertData
import AKS701.CertCorner
import AKS701.CertEdge

/-! A certificate subdivides the p,t rectangle by exact horizontal
and vertical cuts; d = p*t. No measure-zero sets are discarded. -/
namespace AKS701.Law.Cert
set_option maxHeartbeats 1900000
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

theorem from_pair (hk : atPair r i s = true) :
    Bound (v r.g) (T r) (cut i) (cut i*cut s) := by
  rw [cut_mul]; exact corner_bound hk

theorem box_sound (hk : boxOK r i j s t = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : Goal p (p*x) := by
  simp only [boxOK,Bool.and_eq_true] at hk
  obtain ⟨⟨⟨⟨hr,h₁⟩,h₂⟩,h₃⟩,h₄⟩ := hk
  have h := (from_pair h₁).box (from_pair h₂) (from_pair h₃) (from_pair h₄)
    (v_nn _) (affine _) hl hu hi hj
  exact h.finish hs hp (by linarith) (ok_g hr) (upper hr hs)

theorem cover_sound (hk : run i j s t c = true)
    (hi : cut i ≤ p) (hj : p ≤ cut j) (hl : cut s ≤ x) (hu : x ≤ cut t)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hs : Split p (p*x)) : Goal p (p*x) := by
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

theorem all (hk : run 256 2251799813685248 0 M c = true) : CompressionTest θ₀ := by
  apply compression
  intro p d hp hp' hs
  let t := d/p
  have ht : valid t := ⟨div_nonneg hs.1 hp.le,(div_le_one hp).mpr hs.2.1⟩
  have he : p*t = d := mul_div_cancel₀ _ hp.ne'
  rw [← he] at hs ⊢
  rcases le_total p (1/17592186044416) with h|h
  · exact edge ht hp h
  exact cover_sound hk ((by norm_num [cut,M,Q,v] : cut 256 = 1/17592186044416).le.trans h)
    (hp'.trans_eq (by norm_num [cut,M,Q,v]))
    ((by norm_num [cut,M,Q,v] : cut 0 = 0).le.trans ht.1)
    (ht.2.trans_eq (by norm_num [cut,M,Q,v])) hp hp' hs

theorem compression_test : CompressionTest θ₀ := all checked

end
end AKS701.Law.Cert
