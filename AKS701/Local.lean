import AKS701.TwinRect

/-! One physical eight-way splitter, with its timing, two-sided estimates
and sorted-packet guarantees for the next generation. -/
namespace AKS701.Circuit
open Finset
noncomputable section
variable {n c w t s u F g : ℕ} {B J : ℝ} {X : Matrix n w}

def width (c : ℕ) := if c ≤ 2^23 then 1 else 35*c/2^24
def outWidth (c : ℕ) := if c ≤ 2^23 then 1 else 2*width c
def limit (c F : ℕ) : ℝ := if F = 0 then 0 else Cut.μ*c

structure Cell (n : ℕ) where
  D : Data n
  U : Data n
def Cell.live (x : Cell n) := x.D+x.U
def Cell.atTimes (x : Cell n) (s u : ℕ) := stamp s x.D + stamp u x.U
@[simp] theorem Cell.erase_times (x : Cell n) : erase (x.atTimes s u) = x.live := by
  simp [Cell.atTimes,Cell.live]
def Cell.nil (n : ℕ) : Cell n := ⟨0,0⟩
@[simp] theorem Cell.nil_live : (Cell.nil n).live = 0 := by simp [nil,live]
@[simp] theorem Cell.nil_times : (Cell.nil n).atTimes s u = 0 := by simp [nil,atTimes]

def SmallTime (c s u t : ℕ) : Prop :=
  ∃ k : ℕ, c ≤ 2^k ∧ s+(k+1) ≤ t ∧ u+A k+(k+1) ≤ t

structure Ready (x : Cell n) (c s u t : ℕ) : Prop where
  down : Sliced (width c) x.D
  volume : x.U.card ≤ c
  budget : c ≤ 2^23 ∧ SmallTime c s u t ∨
    2^23 < c ∧ ((32*x.D.card ≤ 3*c ∧ s+133 ≤ t ∧ u+318 ≤ t ∧
      (u+371 ≤ t ∨ Sliced (512*width c) x.U)) ∨ (s+185 ≤ t ∧ x.U = 0))

theorem Errors.weaken {C : ℝ} (h : Errors X B) (hB : B ≤ C) : Errors X C := by
  intro p b v hv hb
  have hh := h p b v hv hb
  exact ⟨hh.1.trans (add_le_add_left hB _),hh.2.trans (add_le_add_left hB _)⟩

theorem Ends.weaken {K : ℝ} (h : Ends X J g) (hK : K ≤ J) : Ends X K g := by
  intro p b v hv
  have hh := h p b v hv
  exact ⟨fun he => hh.1 (he.trans hK),fun he => hh.2 (he.trans hK)⟩

theorem ends_zero (X : Matrix n w) : Ends X 0 0 := by
  intro p b v _
  have hl := congrArg (low p b) (split_at X v)
  have hh := congrArg (high p b) (split_at X v)
  rw [low_add] at hl
  rw [high_add] at hh
  constructor <;> intro he _
  · have hz : low p b (total X) = 0 := by exact Nat.eq_zero_of_le_zero (by exact_mod_cast he)
    rw [hz,show low p b (back X v) = 0 by omega]; norm_num
  · have hz : high p b (total X) = 0 := by exact Nat.eq_zero_of_le_zero (by exact_mod_cast he)
    rw [hz,show high p b (front X v) = 0 by omega]; norm_num

theorem exact_one {x : Packet n} (ho : Ordered x) :
    Errors (fun _ : Fin 1 => x) 0 ∧ Ends (fun _ : Fin 1 => x) F F := by
  let Y : Matrix n 1 := fun _ => x
  have hY : ∀ i, Ordered (Y i) := fun _ => ho
  have he : total Y = (x : Data n) := by simp [total,Y]
  constructor
  · intro p b v hv _
    change (low p b (back Y v):ℝ) ≤ _ ∧ (high p b (front Y v):ℝ) ≤ _
    rw [back_low hY,front_high hY p b hv]
    simp [Shuffle.misses,lows,total,Shuffle.amount,Y]
  · intro p b v hv
    change ((low p b (total Y):ℝ) ≤ F → _ → (low p b (back Y v):ℝ) ≤ _) ∧
      ((high p b (total Y):ℝ) ≤ F → _ → (high p b (front Y v):ℝ) ≤ _)
    rw [back_low hY,front_high hY p b hv,he]
    simp only [Shuffle.misses,lows,Fin.sum_univ_one,Y]
    constructor
    · intro h g
      have hl : low p b x ≤ F := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le (hl.trans (g 0)),Nat.cast_zero]; positivity
    · intro h g
      have hh : high p b x ≤ F := by exact_mod_cast h
      have hm := low_high p b x
      rw [Multiset.coe_card] at hm
      have hg : v 0 + F ≤ x.length := g _
      rw [Nat.sub_eq_zero_of_le (show v 0 ≤ low p b x by omega),Nat.cast_zero]; positivity

theorem limit_le (hf : F = 0 ∨ 512*F = c) : limit c F ≤ (F:ℝ) := by
  unfold limit
  split
  · positivity
  · have he : 512*(F:ℝ) = c := by exact_mod_cast (hf.resolve_left (by assumption))
    unfold Cut.μ; linarith [Nat.cast_nonneg (α := ℝ) F]

theorem small_receiver {x : Cell n} (hr : Ready x c s u t) (hc : c ≤ 2^23)
    (hv : 32*x.live.card ≤ 35*c) :
    ∃ z : Packet n, Ordered z ∧ Build (x.atTimes s u) (stamp t z) := by
  have h := hr.down
  rw [width,if_pos hc] at h
  obtain ⟨y,hy,ho⟩ := h.packet
  obtain ⟨k,hk,hd,hu⟩ := (hr.budget.resolve_right (fun h => hc.not_gt h.1)).2
  obtain ⟨v,hv',hb⟩ := sort x.U (hr.volume.trans hk) u
  have he : x.U.card = v.length := hb.size
  have hw : y.length + v.length ≤ 2^(k+1) := by
    rw [← Multiset.coe_card,hy,← he,← Multiset.card_add,pow_succ]
    change x.live.card ≤ _
    omega
  obtain ⟨z,hz,hz'⟩ := meet ho hv' hw hd hu
  rw [hy] at hz'
  exact ⟨z,hz,((Build.refl _).join hb).trans hz'⟩

theorem large_receiver {x : Cell n} (hr : Ready x c s u t) (hc : 2^23 < c)
    (hw : 2^24*width c = 35*c) (hq : 35 ≤ width c) (hv : 32*x.live.card ≤ 35*c) :
    ∃ Z : Matrix n (2*width c), Rect Z (2^18) ∧
      ShiftErrors Z (Cut.bulk c) (Cut.μ*c) ∧ Ends Z (Cut.μ*c) 468 ∧
      Build (x.atTimes s u) (stamp t (total Z)) := by
  have he : 2^24*(width c:ℝ) = 35*c := by exact_mod_cast hw
  have hμ : Cut.μ*c = 658*(width c:ℝ) := by unfold Cut.μ; linarith
  rw [Cut.bulk,hμ]
  rw [Cell.live,Multiset.card_add] at hv
  have hf : x.D.card+x.U.card ≤ 2^19*width c := by omega
  have h18 : A 18 = 167 := by decide
  rcases (hr.budget.resolve_left (fun h => hc.not_ge h.1)).2 with ⟨hm,hd,hu,h⟩|⟨hd,hu⟩
  · have hb : ∃ X : Matrix n (width c), (∀ i, Ordered (X i)) ∧
        heights X = stripe (width c) 0 (0+x.U.card) ∧
        Build (stamp u x.U) (stamp (t-185) (total X)) := by
      rcases h with h|h
      · exact up_early (by omega) (by omega) (by omega) _
      · exact up_packets (by omega) (by omega) (by omega) _ h
    obtain ⟨X,ho,hx,hb⟩ := hb
    have hs : Sliced (width c) (total X) :=
      ⟨X,rfl,by rw [hx]; exact stripe_even (by omega),ho⟩
    rw [hb.size] at hf
    obtain ⟨Z,hz,ha,hg,he'⟩ := twin_rectangle mixedColumn hq hr.down hs hf (mixed_fits hw hm)
      (s := s) (u := t-185) (t := t) (by omega) (by omega)
    exact ⟨Z,hz,ha,hg,((Build.refl _).join hb).trans he'⟩
  · rw [Cell.atTimes,hu,stamp_zero,add_zero]
    have hd' : x.D.card+ (0 : Data n).card ≤ 2^19*width c := by simpa [hu] using hf
    obtain ⟨Z,hz,ha,hg,hb⟩ := twin_rectangle (columnPow 18) hq hr.down (Sliced.empty _ _) hd'
      (by omega) (s := s) (u := s) (t := t) (by omega) (by omega)
    rw [stamp_zero,add_zero] at hb
    exact ⟨Z,hz,ha,hg,hb⟩

theorem splitter {x : Cell n} (hr : Ready x c s u t)
    (hc : c ≤ 2^23 ∨ 2^24*width c = 35*c ∧ 35 ≤ width c)
    (hv : 32*x.live.card ≤ 35*c) (hf : F = 0 ∨ 512*F = c)
    (l : Digit → ℕ) (hs : F+(∑ i, l i)+F = x.live.card) :
    ∃ v : Out n, Build (x.atTimes s u) (stamp t v.all) ∧
      CutOutput v (outWidth c) F l (Cut.bulk c) (limit c F) (Cut.μ*c) := by
  by_cases hl : c ≤ 2^23
  · obtain ⟨z,hz,h⟩ := small_receiver hr hl hv
    let Z : Matrix n 1 := fun _ => z
    have he : total Z = (z : Data n) := by simp [total,Z]
    have eq : x.live.card = (total Z).card := by
      rw [he,Cell.live,Multiset.card_add]; exact h.two_size
    obtain ⟨v,hv',hv''⟩ := readout (Δ := Cut.μ*c) (by decide : 0 < 1)
      (show Shuffle.Balanced (heights Z) from fun _ _ => Nat.le_succ _) (fun _ => hz)
      ((exact_one (F := F) hz).1.weaken
        (show 0 ≤ Cut.bulk c by unfold Cut.bulk Cut.μ; positivity)).shift
      ((exact_one (F := F) hz).2.weaken (limit_le hf)) (by omega : F*1 ≤ F) l (hs.trans eq)
    rw [outWidth,if_pos hl]
    exact ⟨v,by rw [hv',he]; exact h,hv''⟩
  obtain ⟨he,hq⟩ := hc.resolve_left hl
  obtain ⟨Z,hz,ha,hg,hh⟩ := large_receiver hr (by omega) he hq hv
  have eq : x.live.card = (total Z).card := by simpa using hh.erase_card
  obtain ⟨g,hg',hg''⟩ : ∃ g, Ends Z (limit c F) g ∧ g*(2*width c) ≤ F := by
    by_cases h0 : F = 0
    · exact ⟨0,by simpa [limit,h0] using ends_zero Z,by simp⟩
    · have hF := hf.resolve_left h0
      exact ⟨468,by rwa [limit,if_neg h0],by omega⟩
  obtain ⟨v,hv',hv''⟩ := readout (by omega) hz.even hz.sorted ha hg' hg'' l (hs.trans eq)
  rw [outWidth,if_neg hl]
  exact ⟨v,by rw [hv']; exact hh,hv''⟩

end
end AKS701.Circuit
