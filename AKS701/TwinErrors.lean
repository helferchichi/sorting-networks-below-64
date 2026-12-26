import AKS701.Receive

/-! Transfer simultaneous two-colour shuffling estimates to a histogram.
The unshuffled remainders are charged pointwise, at most four per column.
In the bulk bound, retain the density until after the cut imbalance is paid. -/
namespace AKS701.Shuffle
open Finset
noncomputable section
variable {q : ℕ} {L : Layout q (2*q) 2} {xs ys : PairRows q} {u v : Heights (2*q)}
set_option maxHeartbeats 1000000

def TwinProfile (L : Layout q (2*q) 2) (xs ys : PairRows q) (u : Heights (2*q)) :=
  ∃ r s, marks L xs r + marks L ys s ≤ amount u ∧ ∀ S,
    (part u S:ℝ) ≤ count L xs r S + count L ys s S + 4*S.card

theorem twin_profile {a b : Heights (2*q)} (ha : Profile L xs a) (hb : Profile L ys b)
    (hh : ∀ j, a j + b j ≤ u j ∧ u j ≤ a j + b j + 4) :
    TwinProfile L xs ys u := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  refine ⟨r,s,?_,?_⟩
  · rw [← count_all,← count_all,hr,hs]
    have he := sum_le_sum (s := univ) (fun i _ => (hh i).1)
    rw [sum_add_distrib] at he
    exact_mod_cast he
  · intro S
    rw [hr,hs]
    have he := sum_le_sum (s := S) (fun i _ => (hh i).2)
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm S.card] at he
    exact_mod_cast he

theorem twin_ends (hg : twinSparse L xs ys) (hu : TwinProfile L xs ys u)
    (hj : (amount u:ℝ) ≤ 658*q) (hv : ∀ i, 468 ≤ v i) :
    (misses u v:ℝ) ≤ 0.0066 * amount u := by
  obtain ⟨r,s,hh,he⟩ := hu
  let S := excessSet u v
  have hx : (misses u v:ℝ) + part v S = part u S := by exact_mod_cast excess_identity u v
  have hc : 468 * (S.card:ℝ) ≤ part v S := by
    have h := sum_le_sum (s := S) fun i _ => hv i
    rw [sum_const,nsmul_eq_mul,mul_comm] at h
    exact_mod_cast h
  linarith only [he S,hh,hx,hc,hg S r s (hh.trans hj)]

theorem shift_cost {p r z D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : r ≤ z) :
    p*r - p*D ≤ max D z - D := by
  rcases le_total r D with h|h
  · linarith [mul_le_mul_of_nonneg_left h hp,le_max_left D z]
  · linarith [mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr h),le_max_right D z]

theorem nat_diff (a b : ℕ) : (a:ℝ)-b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a-b+b by omega)

theorem twin_errors (hq : 0 < q) (hg : twinWide L xs ys) (hu : TwinProfile L xs ys u)
    (hv : Balanced v) :
    (misses u v:ℝ) ≤ 0.76*(658*q) + max (658*(q:ℝ)) ((amount u - amount v : ℕ):ℝ) ∧
    (misses v u:ℝ) ≤ 0.76*(658*q) + max (658*(q:ℝ)) ((amount v - amount u : ℕ):ℝ) := by
  obtain ⟨r,s,hh,he⟩ := hu
  let S := excessSet u v
  let p := density S
  have hx : (misses u v:ℝ) + part v S = part u S := by exact_mod_cast excess_identity u v
  have hd : (misses u v:ℝ) + amount v = misses v u + (amount u:ℝ) := by exact_mod_cast duality u v
  have hp : 0 ≤ p := (prob S).1
  have hp' : p ≤ 1 := (prob S).2
  have hc : (S.card:ℝ) ≤ 2*q := by exact_mod_cast card_bound S
  have hn : 0 ≤ (q:ℝ) := Nat.cast_nonneg _
  have ha := hg S r s
  unfold weighted at ha
  have hj := rounding hv (by omega) S
  push_cast at hj
  have h : (misses u v:ℝ) ≤
      1157.5*q + p*((amount u:ℝ)-amount v) - max p (1-p)*(658*q) := by
    unfold p at *
    linarith only [hj,hx,hc,he S,ha,mul_le_mul_of_nonneg_left hh hp]
  constructor
  · have hm := mul_le_mul_of_nonneg_right (le_max_left p (1-p)) hn
    have hcost := shift_cost hp hp' (nat_diff (amount u) (amount v)) (D := 658*q)
    linarith only [hn,hm,h,hcost]
  · have hm := mul_le_mul_of_nonneg_right (le_max_right p (1-p)) hn
    have hcost := shift_cost (sub_nonneg.mpr hp') (sub_le_self 1 hp)
      (nat_diff (amount v) (amount u)) (D := 658*q)
    linarith only [hn,hm,h,hcost,hd]
end
end AKS701.Shuffle

namespace AKS701.Circuit
open Finset Shuffle
noncomputable section
variable {q n : ℕ} {L : Layout q (2*q) 2} {xs ys : PairRows q} {Y : Matrix n (2*q)}

theorem errors_of_twin (hq : 0 < q) (h : twinWorks L xs ys) (ho : ∀ j, Ordered (Y j))
    (hl : ∀ p b, TwinProfile L xs ys (lows p b Y))
    (hh : ∀ p b, TwinProfile L.flip xs.reverse ys.reverse (highs p b Y)) :
    ShiftErrors Y (0.76*(658*q)) (658*q) ∧ Ends Y (658*q) 468 := by
  constructor
  · intro p b v hv hbal
    rw [back_low ho,front_high ho p b hv,total_low]
    exact twin_errors hq h.1 (hl p b) hbal
  · intro p b v hv
    rw [back_low ho,front_high ho p b hv,total_low,total_high]
    refine ⟨fun hj hf => twin_ends h.2.1 (hl p b) hj hf,?_⟩
    intro hj hf
    let w (j : Fin (2*q)) := (Y j).length-v j
    have he : misses v (lows p b Y) = misses (highs p b Y) w := by
      apply sum_congr rfl
      intro j _
      have hx := low_high p b (Y j)
      rw [Multiset.coe_card] at hx
      have hj' : v j ≤ (Y j).length := hv j
      unfold highs lows w
      omega
    rw [he]
    exact twin_ends h.2.2 (hh p b) hj (fun j => by unfold w; have := hf j; omega)
end
end AKS701.Circuit
