import AKS701.WaveFinish

/-! Real logarithms, padding, the two explicit cutoffs and the limit.
All four results in this file retain their local network premise. -/
namespace AKS701.Wave
open SortingDepth Filter
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {n : ℕ}

def slope (Z : Param) : ℝ := (168*(Z.z:ℝ)+16503)/Z.x
def offset (Z : Param) : ℝ := 320168*(Z.z:ℝ)+16503

theorem arbitrary (H : Large Z) (H₂ : Large Z.twice) (hn : Z.b^63 < n) :
    Achieved n (slope Z * Real.logb 2 n + offset Z) := by
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt Z.b_gt)) hn
  let d := Nat.clog Z.b n
  have hd : 64 ≤ d := (Nat.lt_clog_iff_pow_lt Z.b_gt).mpr hn
  have hle : n ≤ Z.b^d := Nat.le_pow_clog Z.b_gt n
  obtain ⟨S,hs,hD⟩ := power H H₂ hd
  let T := S.restrictWires n hle
  refine ⟨T,restrictWires_sorts _ _ _ (hs Bool),?_⟩
  have hc : T.depth ≤ (168*Z.z+16503)*d+320000*Z.z :=
    (restrictWires_depth_le _ _ _).trans hD
  have hr : (T.depth:ℝ) ≤ (168*(Z.z:ℝ)+16503)*d+320000*(Z.z:ℝ) := by exact_mod_cast hc
  have hp : (0:ℝ) < Z.x := by exact_mod_cast Z.x_pos
  have hg := mul_le_mul_of_nonneg_left (log_lower Z.b_gt (k := Z.x) rfl hn1).le
    (show 0 ≤ slope Z by unfold slope; positivity)
  have hw : slope Z * ((Z.x:ℝ)*((d:ℝ)-1)) = (168*(Z.z:ℝ)+16503)*((d:ℝ)-1) := by
    unfold slope; field_simp
  change slope Z * ((Z.x:ℝ)*((d:ℝ)-1)) ≤ _ at hg
  rw [hw] at hg
  unfold offset; linarith

def certificate (H : Large Z) (H₂ : Large Z.twice) :
    UpperBoundCertificate (slope Z) (offset Z) where
  threshold := Z.b^63+1
  network _ hn := arbitrary H H₂ hn

theorem at_log (H : Large Z) (H₂ : Large Z.twice) (hn : 63*(Z.x:ℝ) < Real.logb 2 n) :
    Achieved n (slope Z * Real.logb 2 n + offset Z) := by
  apply arbitrary H H₂
  by_contra! he
  have hp : 0 < n := by
    by_contra! h
    have hx : n = 0 := by omega
    rw [hx, Nat.cast_zero,Real.logb_zero] at hn
    exact (not_lt_of_ge (by positivity)) hn
  have hw : (n:ℝ) ≤ 2^(Z.x*63) := by
    have hk : n ≤ 2^(Z.x*63) := by rw [pow_mul]; exact he
    exact_mod_cast hk
  have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hw
  rw [← Real.rpow_natCast,Real.logb_rpow (by norm_num) (by norm_num),Nat.cast_mul] at hh
  norm_num at hh; linarith

def Ten : Param := ⟨10000,le_rfl⟩
def TwentyFive : Param := ⟨25000,by decide⟩

theorem below_100 (H : Large Ten) (H₂ : Large Ten.twice)
    (hn : 230000000 ≤ Real.logb 2 n) : Achieved n (99*Real.logb 2 n) := by
  apply (at_log H H₂ (n := n) (by rw [show Ten.x = 19999 by rfl]; norm_num; linarith)).weaken
  rw [slope,offset,show Ten.x = 19999 by rfl,show Ten.z = 10000 by rfl]
  norm_num; linarith

theorem at_85 (H : Large TwentyFive) (H₂ : Large TwentyFive.twice)
    (hn : 13000000000 ≤ Real.logb 2 n) : Achieved n (85*Real.logb 2 n) := by
  apply (at_log H H₂ (n := n) (by rw [show TwentyFive.x = 49999 by rfl]; norm_num; linarith)).weaken
  rw [slope,offset,show TwentyFive.x = 49999 by rfl,show TwentyFive.z = 25000 by rfl]
  norm_num; linarith

/-- For a single Z one obtains a fixed certificate with an intercept.
For 84 take the infimum only after bounding the limsup for each Z. -/
theorem limsup_84_of_large (H : ∀ Z : Param, 5 ∣ Z.z → Large Z) :
    limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop ≤ 84 := by
  let R := limsup (fun n : ℕ => (minimum n : ℝ) / Real.logb 2 n) atTop
  by_contra! h
  change 84 < R at h
  obtain ⟨m,hm⟩ := exists_nat_gt (16587/(R-84))
  let Q : Param := ⟨5*(m+2000),by omega⟩
  have hd : 5 ∣ Q.z := dvd_mul_right _ _
  have hd' : 5 ∣ Q.twice.z := dvd_mul_of_dvd_right hd 2
  have hh : R ≤ slope Q := (certificate (H Q hd) (H Q.twice hd')).limsup_bound
  have hpos : (0:ℝ) < Q.x := by exact_mod_cast Q.x_pos
  have hx : (Q.x:ℝ) = 2*Q.z-1 := by
    have he : Q.x + 1 = 2*Q.z := by have := Q.large; unfold Param.x; omega
    have he' : (Q.x:ℝ)+1 = 2*Q.z := by exact_mod_cast he
    linarith
  have he : (m:ℝ) ≤ Q.x := by
    exact_mod_cast (by change m ≤ 2*(5*(m+2000))-1; omega : m ≤ Q.x)
  have hlim := (div_lt_iff₀ (by linarith : 0 < R-84)).mp (hm.trans_le he)
  have hmul := (le_div_iff₀ hpos).mp hh
  nlinarith

end
end AKS701.Wave
