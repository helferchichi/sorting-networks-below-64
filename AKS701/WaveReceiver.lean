import AKS701.WaveReadout

/-! Physical local operations. The large case is isolated. The exact
receiver uses the earlier unconditional sorter on the upward arrival
and a binary merge, with both arrival deadlines checked separately. -/
namespace AKS701.Wave
open Circuit
noncomputable section
set_option maxHeartbeats 1000000
variable {Z : Param} {d t i j k n c F : ℕ}

theorem logsort (M : Data n) (h : M.card ≤ 2^k) (s : ℕ) :
    ∃ y : Packet n, Ordered y ∧ Build (stamp s M) (stamp (s+196*k) y) := by
  obtain ⟨v,hv,_⟩ := prepare_eq M.toList (m := 2^k) (by simpa using h)
  rw [Multiset.coe_toList] at hv
  obtain ⟨S,hs,hD⟩ := achieved_196 (2^k) (by positivity)
  have ht : S.depth ≤ 196*k := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num)] at hD
    exact_mod_cast hD
  rw [← hv]
  exact ordered_output S v s ht (fun _ _ => hs Bool _)

theorem exact_receiver (x : Cell n) {s u : ℕ} (hd : Sliced 1 x.D)
    (hv : x.live.card ≤ 2^k) (hs : s+k ≤ t) (hu : u+196*k+k ≤ t) :
    ∃ y : Packet n, Ordered y ∧ Build (x.atTimes s u) (stamp t y) := by
  obtain ⟨z,hz,ho⟩ := hd.packet
  rw [Cell.live,Multiset.card_add] at hv
  obtain ⟨a,ha,h⟩ := logsort x.U (k := k) (by omega) u
  have hw : z.length + a.length ≤ 2^k := by
    have he : x.U.card = a.length := h.size
    rw [← Multiset.coe_card,hz]; omega
  obtain ⟨y,hy,he⟩ := meet ho ha hw hs hu
  rw [hz] at he
  exact ⟨y,hy,((Build.refl _).join h).trans he⟩

theorem CellWait (x : Cell n) {s u : ℕ} (hs : s ≤ t) (hu : u ≤ t) :
    Build (x.atTimes s u) (stamp t x.live) := by
  rw [Cell.live,stamp_add]
  exact (Build.later _ hs).join (Build.later _ hu)

def Small (Z : Param) (d t i : ℕ) := lc Z d t i ≤ 56*(Z.z:ℤ)

theorem receive (H : Large Z) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : x.live.card ≤ 2*cap Z d t i) (ht : cap Z d t i ≤ Z.u*x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D)
    (hf : F = 0 ∨ Z.g*F = cap Z d t i) (hl : 2*F ≤ x.live.card) :
    ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) y) ∧ Local Z (cap Z d t i) F y ∧ (Small Z d t i → Ordered y) := by
  obtain ⟨hs,hu,he⟩ := times h ha
  by_cases hm : Small Z d t i
  · have hw : x.live.card ≤ 2^(56*Z.z+1) := by
      apply hv.trans
      rw [pow_succ']
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_right (by decide)
      unfold Small at hm; omega
    obtain ⟨y,ho,hb⟩ := exact_receiver x (hd hm) hw hs (he hm)
    have hl' : x.live.card = y.length := by simpa [Cell.live] using hb.two_size
    exact ⟨y,hb,ordered_local ho hf (hl.trans_eq hl'),fun _ => ho⟩
  have hw : 2^(54*Z.z) ≤ x.live.card := by
    apply Nat.le_of_mul_le_mul_left _ Z.u_pos
    apply le_trans _ ht
    rw [Param.u,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold Small at hm; omega
  let s := clock Z d t i - 56*Z.z
  have hw' := CellWait x (s := fromTop Z d t i) (u := fromBot Z d t i) (t := s)
    (by unfold s; omega) (by unfold s; omega)
  obtain ⟨y,hb,hy⟩ := H x.live s hw hv hf hl
  exact ⟨y,(hw'.trans hb).later_end (by unfold send s; omega),hy,fun hl => (hm hl).elim⟩

theorem splitter (H : Large Z) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : x.live.card ≤ 2*cap Z d t i) (ht : cap Z d t i ≤ Z.u*x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (l : Fin Z.b → ℕ)
    (hs : fringe Z d t i+(∑ j, l j)+fringe Z d t i = x.live.card) :
    ∃ v : Out Z n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) v.all) ∧ CutOutput v Z (cap Z d t i) (fringe Z d t i) l (Small Z d t i) := by
  obtain ⟨y,hb,hc,ho⟩ := receive H h ha x hv ht hd (fringe_spec ha) (by omega)
  have hl : x.live.card = y.length := by simpa [Cell.live] using hb.two_size
  obtain ⟨v,he,hv'⟩ := readout hc ho l (hs.trans hl)
  exact ⟨v,by rw [he]; exact hb,hv'⟩
end
end AKS701.Wave
