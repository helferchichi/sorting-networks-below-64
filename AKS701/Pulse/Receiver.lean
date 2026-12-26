import AKS701.Pulse.Budget
import AKS701.Pulse.Reserve
import AKS701.Pulse.Clock

/-! ## Pulse: Cover -/

/-!
Independent preprocessing. Short residual words pass unaltered, and all
of their possible values are included in the deterministic cover.
-/
namespace AKS701.Pulse
open Law Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {Z : Param} {A D B : Type} [Fintype A] [Fintype D] [Fintype B] {l k m a : ℕ}

theorem num_split (x : Bits (A ⊕ D)) :
    (num x:ℝ) = (num (x ∘ Sum.inl):ℝ) + (num (x ∘ Sum.inr):ℝ) := by
  rw [num_sum,num_sum,num_sum,Fintype.sum_sum_type]; rfl

theorem N_split (A D : Type) [Fintype A] [Fintype D] : N (A ⊕ D) = N A + N D := by
  simp [N,Fintype.card_sum]

theorem few_right (x : Bits (A ⊕ D)) : few (x ∘ Sum.inr) ≤ few x := by
  have hl : (num (x ∘ Sum.inl):ℝ) ≤ N A := by unfold N; exact_mod_cast num_le _
  rw [few,few,num_split x,N_split]
  exact min_le_min (le_add_of_nonneg_left (by positivity)) (by linarith)

theorem close_same (x : Bits A) : CloseCount x x := by
  have h : (num x:ℝ) ≤ N A := by unfold N; exact_mod_cast num_le _
  constructor <;> linarith [show (0:ℝ) ≤ num x by positivity]

theorem close_sum {x : Bits (A ⊕ D)} {y : Bits A} {z : Bits D}
    (hy : CloseCount (x ∘ Sum.inl) y) (hz : CloseCount (x ∘ Sum.inr) z) :
    CloseCount x (Sum.elim y z) := by
  unfold CloseCount
  rw [num_split x,num_split (Sum.elim y z),N_split]
  change (num y:ℝ)+num z ≤ _ ∧ N A+N D-((num y:ℝ)+num z) ≤ _
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]

theorem close_perm {x y : Bits A} (h : CloseCount x y) (e : B ≃ A) :
    CloseCount (x ∘ e) (y ∘ e) := by
  rw [CloseCount,num_map,num_map,N,Fintype.card_congr e]; exact h

theorem ham_sum (x y : Bits A) (u v : Bits D) :
    ham (Sum.elim x u) (Sum.elim y v) = ham x y + ham u v := by
  rw [ham,Fintype.sum_sum_type]; rfl

theorem ham_same (x : Bits A) : ham x x = 0 := by simp [ham,delta]

def together (s : Finset (Bits A)) (t : Finset (Bits D)) : Finset (Bits (A ⊕ D)) :=
  (s ×ˢ t).image (fun z => Sum.elim z.1 z.2)

theorem together_mem {s : Finset (Bits A)} {t : Finset (Bits D)} {x : Bits A} {y : Bits D}
    (hx : x ∈ s) (hy : y ∈ t) : Sum.elim x y ∈ together s t :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem together_card (s : Finset (Bits A)) (t : Finset (Bits D)) :
    #(together s t) ≤ #s*#t := card_image_le.trans_eq (card_product _ _)

def Covers (Z : Param) (l : ℕ) (f : Bits A → Bits A) (s : Finset (Bits A)) :=
  ∀ x, ∃ z ∈ s, CloseCount x z ∧ ham (f x) z ≤ 2*tol Z l (few x)

structure Ready (Z : Param) (l k : ℕ) (f : Bits A → Bits A) : Prop where
  net : Net k f
  family : ∃ s, (#s:ℝ) ≤ exp (room Z l) ∧ Covers Z l f s

theorem shield {f : Bits A → Bits A} {s : Finset (Bits A)} (hn : Net k f)
    (hc : Covers Z l f s) (hm : Fintype.card A+Fintype.card D = m)
    (hr : (#s:ℝ)*2^(Fintype.card D) ≤ exp (room Z l)) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l k g := by
  let i : (A ⊕ D) ≃ Fin m := Fintype.equivOfCardEq (by rw [Fintype.card_sum,hm,Fintype.card_fin])
  let t := together s (univ : Finset (Bits D))
  refine ⟨_,((hn.bypass D).pre i).post i.symm,t.image (fun z => z ∘ i.symm),?_,?_⟩
  · have h₁ : #(t.image (fun z => z ∘ i.symm)) ≤ #s*2^(Fintype.card D) := by
      apply card_image_le.trans
      apply (together_card _ _).trans
      simp [Bits]
    exact (show (↑(#(t.image (fun z => z ∘ i.symm))):ℝ) ≤ (#s:ℝ)*2^(Fintype.card D)
      by exact_mod_cast h₁).trans hr
  intro x
  let y := x ∘ i
  obtain ⟨z,hz,hs,hh⟩ := hc (y ∘ Sum.inl)
  let w := Sum.elim z (y ∘ Sum.inr)
  refine ⟨w ∘ i.symm,mem_image.mpr ⟨w,together_mem hz (mem_univ _),rfl⟩,?_,?_⟩
  · have he : y ∘ i.symm = x := by ext; simp [y]
    have hw : CloseCount y w := close_sum hs (close_same _)
    exact he ▸ close_perm hw i.symm
  · change ham ((bypass D f y) ∘ i.symm) (w ∘ i.symm) ≤ _
    rw [ham_map,bypass,show w = Sum.elim z (y ∘ Sum.inr) from rfl,ham_sum,ham_same,add_zero]
    have h₀ : few (y ∘ Sum.inl) ≤ few x := (few_part y).trans_eq (few_perm x i)
    exact hh.trans (mul_le_mul_of_nonneg_left (tol_mono Z l h₀) (by norm_num))

theorem bits_card (A : Type) [Fintype A] :
    (#(univ : Finset (Bits A)):ℝ) = 2^(Fintype.card A) := by simp [Bits]

theorem uncovered (k : ℕ) (hr : (2:ℝ)^m ≤ exp (room Z l)) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l k g := by
  refine ⟨id,Net.identity _ _,univ,by simpa [Bits] using hr,fun x =>
    ⟨x,mem_univ _,close_same _,?_⟩⟩
  rw [id_eq,ham_same]
  exact mul_nonneg (by norm_num) (tol_nn _ _ _)

theorem prepare (ht : CompressionTest θ₀) (ha : Mode Z l a m) (hl : a+Z.block ≤ l)
    (hm : m ≤ 2*2^l) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l a g := by
  have hr := entropy_room ha.le hl
  by_cases hw : m < 2^a
  · exact uncovered _ ((pow_le_pow_right₀ (by norm_num) (show m ≤ 2*2^a by omega)).trans hr)
  let w := m/2^a
  have hw' : 0 < w := Nat.div_pos (by omega) (by positivity)
  have hi : 2^a*w ≤ m := Nat.mul_div_le m (2^a)
  have hj : m-2^a*w ≤ 2^a := by
    have he : m%2^a+2^a*w = m := Nat.mod_add_div _ _
    have := Nat.mod_lt m (by positivity : 0 < 2^a)
    omega
  have hv : (2:ℝ)^a*w ≤ 2*2^l := by exact_mod_cast hi.trans hm
  obtain ⟨η,he,hη,hn⟩ := noise_room ha.le hl hw' hv
  obtain ⟨A,u,v,r,hA,C,f,s,hp⟩ := packed (a := a) ht (by norm_num [θ₀]) (by norm_num [θ₀])
    he hw' (R := 2^a*(w:ℝ)) (by push_cast; exact le_rfl) hη
  have hN : N A = 2^a*(w:ℝ) := by rw [N,hA]; push_cast; rfl
  have hb : N A ≤ m := by rw [N,hA]; exact_mod_cast hi
  have hc : Covers Z l f s := by
    intro x
    obtain ⟨z,hz,hs,hg⟩ := hp.cover x
    refine ⟨z,hz,hs,?_⟩
    rw [few_eq]
    exact hg.trans (prep_cost (dens_valid x) (Nnonneg A) (hN.le.trans hv) (ha.mono hb) he
      (hp.hi x) (by rw [hN]; exact hn))
  apply shield (D := Fin (m-2^a*w)) hp.net hc (by rw [Fintype.card_fin,hA]; omega)
  rw [Fintype.card_fin]
  apply le_trans _ hr
  have hh : (#s:ℝ) ≤ 2^(2^a:ℕ) := by exact_mod_cast hp.count
  rw [two_mul (2^a:ℕ),pow_add]
  exact mul_le_mul hh (pow_le_pow_right₀ (by norm_num) hj) (by positivity) (by positivity)

end
end AKS701.Pulse

/-! ## Pulse: Common -/

/-!
A single polar ordering stage, for arbitrary input cardinality. Its
shuffle and output permutation are chosen simultaneously for all words.
-/
namespace AKS701.Pulse
open Law Real Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] {m k l : ℕ} {Z : Param}

theorem av_inl (D : Type) [Fintype D] [DecidableEq D] (p : ℝ) (f : Bits A → ℝ) :
    av p (fun x : Bits (A ⊕ D) => f (x ∘ Sum.inl)) = av p f := by
  unfold av
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow A D Bool).symm
    (fun x => prob p x * f (x ∘ Sum.inl)),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  change ∑ y : Bits D, prob p (Sum.elim x y) * f x = _
  have he (y : Bits D) : prob p (Sum.elim x y) = prob p x * prob p y := by
    rw [prob,Fintype.prod_sum_type]; rfl
  simp_rw [he]
  rw [← sum_mul,← mul_sum,prob_total,mul_one]

theorem rem_polar (hl : Z.cut ≤ l) : (2:ℝ)^Z.polar ≤ Z.thin*2^l := by
  have hu := Z.sizes.1
  have hh := intake_price (hu.trans Z.fast_le) (by unfold Param.cut at hl; omega : Z.polar+Z.block ≤ l)
  have ht : Z.thin ≤ 1 := by
    have hx := pow_le_one₀ Z.r0_pos.le Z.r0_le (n := 3)
    unfold Param.thin; linarith
  linarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right Z.thin_pos.le ht)
    (show (0:ℝ) ≤ 2^l by positivity),show (0:ℝ) ≤ 2^Z.polar by positivity,
    show 0 ≤ (l:ℝ)*2^Z.polar by positivity]

theorem polar_mean (ho : OrderingTest φ₀) (hl : Z.cut ≤ l) (hm : Fintype.card A = m) :
    ∃ (g : Bits A → Bits (Fin m)) (t : Fin m → ℝ), Net Z.polar g ∧
      (∀ p, Monotone (threshold t p)) ∧ ∀ p, valid p →
        av p (fun x => ham (g x) (threshold t p)) ≤ N A*(4*φ₀^Z.polar*√(rare p))+Z.thin*2^l := by
  let b := Z.polar
  let d := m%2^b
  let u := 2^b*(m/2^b)
  have hd : d+u = m := Nat.mod_add_div _ _
  have hd' : d ≤ 2^b := (Nat.mod_lt _ (by positivity)).le
  have hU : 2^b ∣ Fintype.card (Fin u) := by rw [Fintype.card_fin]; exact dvd_mul_right _ _
  obtain ⟨B,tB,eB,hB,f,q,hf,hq⟩ := ordering ho (by norm_num [φ₀]) le_rfl hU
  let i : (Fin u ⊕ Fin d) ≃ A := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hm]; omega)
  let o : Fin m ≃ (B ⊕ Fin d) := Fintype.equivOfCardEq
    (by rw [Fintype.card_sum,hB,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]; omega)
  let s : B ⊕ Fin d → ℝ := Sum.elim q (fun _ => 0)
  obtain ⟨r,hr⟩ := exists_sorting_perm (fun j => -s (o j))
  let j := r.symm.trans o
  refine ⟨_,s ∘ j,((hf.bypass (Fin d)).pre i).post j,?_,?_⟩
  · intro p x y hxy
    have he : -s (j x) ≤ -s (j y) := hr hxy
    simp only [threshold,Function.comp_apply,Bool.le_iff_imp,decide_eq_true_eq]
    intro h; linarith
  intro p hp
  have he (x : Bits A) :
      ham (bypass (Fin d) f (x ∘ i) ∘ j) (threshold (s ∘ j) p) ≤
        ham (f ((x ∘ i) ∘ Sum.inl)) (threshold q p) + N (Fin d) := by
    change ham (bypass (Fin d) f (x ∘ i) ∘ j) (threshold s p ∘ j) ≤ _
    rw [ham_map]
    exact ham_bypass (Fin d) f (x ∘ i) (threshold s p)
  apply (av_mono hp he).trans
  rw [av_add,av_const,av_map p i (fun y => ham (f (y ∘ Sum.inl)) (threshold q p)),
    av_inl (Fin d) p (fun y => ham (f y) (threshold q p))]
  apply add_le_add ((hq p hp).trans _) _
  · have hw : N (Fin u) ≤ N A := by
      rw [N,N,hm,Fintype.card_fin]; exact_mod_cast (by omega : u ≤ m)
    have hz : 0 ≤ φ₀ := by norm_num [φ₀]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  · rw [N,Fintype.card_fin]
    exact (show (d:ℝ) ≤ 2^Z.polar by exact_mod_cast hd').trans (rem_polar hl)

theorem select_order [Nonempty A] (ho : OrderingTest φ₀) (hl : Z.cut ≤ l) (hm : Fintype.card A = m)
    (hv : m ≤ 2*2^l) (s : Finset (Bits A))
    (hs : (#s:ℝ)*(N A+1) ≤ exp (N A*(Z.thin*2^l/N A)^2/2)) :
    ∃ g : Bits A → Bits (Fin m), Net Z.polar g ∧ ∀ x y : Bits A, ∀ z ∈ s,
      CloseCount x z → ham y z ≤ 4*tol Z l (few x) →
        (Wave.wrong (Wave.zeros (g y)):ℝ) ≤ 8*tol Z l (few x) := by
  have hn := Npos A
  have hr := Z.thin_pos
  have ht : 0 < Z.thin*2^l/N A := by positivity
  obtain ⟨g,t,hg,hmon,hav⟩ := polar_mean ho hl hm
  obtain ⟨e,he⟩ := uniform_centers s (fun z y => ham (g y) (threshold t (dens z)))
    (fun _ => hg.stable _) ht hs
  refine ⟨_,hg.pre e,?_⟩
  intro x y z hz hc hdist
  apply (wrong_le _ _ (hmon (dens z))).trans
  apply (ham_tri (g (y ∘ e)) (g (z ∘ e)) _).trans
  have h₁ := hg.nonexp (y ∘ e) (z ∘ e)
  rw [ham_map] at h₁
  have h₂ := (he z hz).trans (add_le_add_left (hav (dens z) (dens_valid z)) _)
  rw [mul_div_cancel₀ _ hn.ne'] at h₂
  have h₃ : N A*rare (dens z) ≤ 2*few x := by
    rw [few_eq,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left hc.pop hn.le
  have hw : N A ≤ 2*2^l := by rw [N,hm]; exact_mod_cast hv
  linarith [polar_cost Z (dens_valid z) hn.le hw h₃,tol_lo Z l (few x),tol_nn Z l (few x)]

end
end AKS701.Pulse

/-! ## Pulse: Columns -/

/-!
At intermediate volumes only the upward packet is sorted in independent
columns. We encode each column by one cut, not by its entire word.
-/
namespace AKS701.Pulse
open Law Real Finset Circuit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {Z : Param} {m n k l d q w : ℕ}

theorem bag_eq (x : Fin m → Key n) : bagOf x = (↑(List.ofFn x):Data n) := by
  rw [Wave.section_all]; rfl

theorem bits_mask (x : Fin m → Key n) (p : Input n) (b : ℕ) :
    readBits x p b = Wave.word (Wave.mask p b x) := Wave.slots_word x p b

theorem zeros_size (x : Bits (Fin d)) : #(Wave.zeros x) = zeros x := by
  simp [zeros,Wave.zeros]

theorem raw_net (S : ComparatorNetwork d) (hd : S.depth ≤ k) : Net k (fun x => S.exec x) := by
  refine ⟨fun _ _ => Wave.exec_mono S _ _,fun x => ?_,?_⟩
  · rw [num_zeros,num_zeros,zeros_size,zeros_size,zeros_exec]
  intro n x s
  obtain ⟨y,hy,he⟩ := Wave.emulate_visible S (Equiv.refl _) x s hd
  refine ⟨y,by rw [bag_eq,bag_eq]; exact hy,?_⟩
  intro p b
  rw [bits_mask,bits_mask,he]
  funext i
  simp [Wave.word,Wave.mem_pattern]

theorem column_net (hd : d ≤ 2^w) :
    ∃ g : Bits (Fin d) → Bits (Fin d), Net (196*w) g ∧ ∀ x, Monotone (g x) := by
  rcases Nat.eq_zero_or_pos d with hd₀|hd₀
  · subst d
    exact ⟨id,Net.identity _ _,fun _ i => Fin.elim0 i⟩
  obtain ⟨S,hs,hD⟩ := achieved_196 d hd₀
  have hl : logb 2 (d:ℝ) ≤ w := by
    apply (logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr
    rw [rpow_natCast]; exact_mod_cast hd
  have ht : S.depth ≤ 196*w := by
    exact_mod_cast hD.trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  exact ⟨_,raw_net S ht,fun x => hs Bool x⟩

def stripe (q : ℕ) (g : Bits (Fin d) → Bits (Fin d)) (x : Bits (Fin q × Fin d)) :
    Bits (Fin q × Fin d) := fun i => g (fun j => x (i.1,j)) i.2

theorem stripe_net {g : Bits (Fin d) → Bits (Fin d)} (hg : Net k g) (q : ℕ) :
    Net k (stripe q g) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h i
    exact hg.mono (show (fun j => x (i.1,j)) ≤ fun j => y (i.1,j) from fun _ => h _) _
  · intro x
    rw [num_sum,num_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    have hh := hg.conserve (fun j => x (i,j))
    rw [num_sum,num_sum] at hh; exact hh
  intro n x s
  choose y hy hm using fun i : Fin q => hg.build (fun j => x (i,j)) s
  refine ⟨fun i => y i.1 i.2,?_,fun p b => funext (fun i => congrFun (hm i.1 p b) i.2)⟩
  rw [bagOf,bagOf,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact Build.collect (fun i _ => hy i)

theorem stripe_cover {g : Bits (Fin d) → Bits (Fin d)} (hg : Net k g) (ho : ∀ x, Monotone (g x))
    (q : ℕ) (Z : Param) (l : ℕ) :
    ∃ s, #s ≤ (d+1)^q ∧ Covers Z l (stripe q g) s := by
  let code (a : Fin q → Fin (d+1)) (i : Fin q × Fin d) := decide ((a i.1).val ≤ i.2.val)
  refine ⟨univ.image code,card_image_le.trans (by simp),?_⟩
  intro x
  let y := stripe q g x
  refine ⟨y,?_,?_,?_⟩
  · have hi (i : Fin q) : zeros (fun j => y (i,j)) ≤ d := by
      rw [← zeros_size]; simpa using card_le_univ (Wave.zeros (fun j => y (i,j)))
    let a (i : Fin q) : Fin (d+1) := ⟨_,Nat.lt_succ_of_le (hi i)⟩
    refine mem_image.mpr ⟨a,mem_univ _,?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    unfold code; rw [decide_eq_true_eq]
    exact (exact_cut (fun j => y (i.1,j)) (ho (fun j => x (i.1,j))) i.2).symm
  · have he : (num y:ℝ) = num x := (stripe_net hg q).conserve _
    rw [CloseCount,he]; exact close_same x
  · change ham y y ≤ _
    rw [ham_same]; exact mul_nonneg (by norm_num) (tol_nn _ _ _)

theorem columns (Z : Param) (hl : Z.block ≤ l) (hm : m ≤ 2*2^l) :
    ∃ g : Bits (Fin m) → Bits (Fin m), Ready Z l (196*Z.block) g := by
  let q := 2^(l+1-Z.block)
  let d := m/q
  have hq : 0 < q := by unfold q; positivity
  have hd : d ≤ 2^Z.block := by
    apply Nat.le_of_mul_le_mul_left _ hq
    apply (Nat.mul_div_le _ _).trans (hm.trans _)
    rw [show q = 2^(l+1-Z.block) from rfl,← pow_add,Nat.sub_add_cancel
      (by omega : Z.block ≤ l+1),pow_succ']
  obtain ⟨g,hg,ho⟩ := column_net hd
  obtain ⟨s,hs,hc⟩ := stripe_cover hg ho q Z l
  apply shield (D := Fin (m%q)) (stripe_net hg q) hc
  · simp only [Fintype.card_fin,Fintype.card_prod]
    exact Nat.div_add_mod m q
  rw [Fintype.card_fin]
  apply le_trans _ (block_room hl)
  rw [two_mul,pow_add]
  have hd' : (d:ℝ) ≤ 2^Z.block := by exact_mod_cast hd
  have hh : (#s:ℝ) ≤ (d+1:ℝ)^q := by exact_mod_cast hs
  have ht : (2:ℝ) ≤ 2^Z.block+1 := by linarith [one_le_pow₀ (n := Z.block) (by norm_num : (1:ℝ) ≤ 2)]
  exact mul_le_mul (hh.trans (pow_le_pow_left₀ (by positivity) (by linarith) q))
    ((pow_le_pow_right₀ (by norm_num) (Nat.mod_lt m hq).le).trans
      (pow_le_pow_left₀ (by norm_num) ht q)) (by positivity) (by positivity)

end
end AKS701.Pulse

/-! ## Pulse: Joint -/

/-! The fixed permutation is certified on the synchronous realization of
the local circuit. We run that same Boolean map on staggered arrivals. -/
namespace AKS701.Pulse
open Law Finset Circuit
open Wave (word mask pattern rotate monotone_pattern pattern_card)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]
  {m k j n l s u t F : ℕ} {Z : Param} {f : Bits A → Bits A} {g : Bits D → Bits D}

def both (f : Bits A → Bits A) (g : Bits D → Bits D) (x : Bits (A ⊕ D)) : Bits (A ⊕ D) :=
  Sum.elim (f (x ∘ Sum.inl)) (g (x ∘ Sum.inr))

theorem both_build (hf : Net k f) (hg : Net j g) (x : A → Key n) (y : D → Key n)
    (hs : s+k ≤ t) (hu : u+j ≤ t) :
    ∃ z : (A ⊕ D) → Key n, Build (stamp s (bagOf x) + stamp u (bagOf y)) (stamp t (bagOf z))
    ∧ ∀ p r, readBits z p r = both f g (readBits (Sum.elim x y) p r) := by
  obtain ⟨a,ha,ha'⟩ := hf.build x s
  obtain ⟨b,hb,hb'⟩ := hg.build y u
  refine ⟨Sum.elim a b,?_,?_⟩
  · unfold bagOf; rw [Fintype.sum_sum_type,stamp_add]
    exact (ha.later_end hs).join (hb.later_end hu)
  intro p r
  funext i; cases i with
  | inl i => exact congrFun (ha' p r) i
  | inr i => exact congrFun (hb' p r) i

theorem both_net (hf : Net k f) (hg : Net j g) : Net (k+j) (both f g) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h i
    cases i with
    | inl i => exact hf.mono (show x ∘ Sum.inl ≤ y ∘ Sum.inl from fun _ => h _) i
    | inr i => exact hg.mono (show x ∘ Sum.inr ≤ y ∘ Sum.inr from fun _ => h _) i
  · intro x; rw [num_split,num_split x]
    exact congrArg₂ (·+·) (hf.conserve (x ∘ Sum.inl)) (hg.conserve (x ∘ Sum.inr))
  intro n x s
  obtain ⟨z,hz,hz'⟩ := both_build hf hg (x ∘ Sum.inl) (x ∘ Sum.inr)
    (s := s) (u := s) (t := s+(k+j)) (by omega) (by omega)
  have he : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := by ext i; cases i <;> rfl
  rw [he] at hz'
  refine ⟨z,?_,hz'⟩
  unfold bagOf; rw [Fintype.sum_sum_type,stamp_add]; exact hz

theorem joint_order [Nonempty (A ⊕ D)] (ho : OrderingTest φ₀) (hl : Z.cut ≤ l)
    (hm : Fintype.card (A ⊕ D) = m) (hv : m ≤ 2*2^l)
    (hf : Ready Z l k f) (hg : Ready Z l j g) :
    ∃ h : Bits (A ⊕ D) → Bits (Fin m), Net Z.polar h ∧
      ∀ x, (Wave.wrong (Wave.zeros (h (both f g x))):ℝ) ≤ 8*tol Z l (few x) := by
  obtain ⟨a,ha,ha'⟩ := hf.family
  obtain ⟨b,hb,hb'⟩ := hg.family
  have hc : (#(together a b):ℝ) ≤ (#a:ℝ)*#b := by exact_mod_cast together_card a b
  have hw : N (A ⊕ D) ≤ 2*2^l := by rw [N,hm]; exact_mod_cast hv
  have hr := centers_room (by unfold Param.cut at hl; omega : Z.block ≤ l) (Npos _) hw
    (by positivity) ha (by positivity) hb
  obtain ⟨h,hh,hh'⟩ := select_order ho hl hm hv (together a b)
    ((mul_le_mul_of_nonneg_right hc (by linarith [Nnonneg (A ⊕ D)] : 0 ≤ N (A ⊕ D)+1)).trans hr)
  refine ⟨h,hh,fun x => ?_⟩
  obtain ⟨y,hy,cy,dy⟩ := ha' (x ∘ Sum.inl)
  obtain ⟨z,hz,cz,dz⟩ := hb' (x ∘ Sum.inr)
  apply hh' x _ _ (together_mem hy hz) (close_sum cy cz)
  rw [both,ham_sum]
  linarith [tol_mono Z l (few_part x),tol_mono Z l (few_right x)]

theorem pattern_fix {h : Bits (Fin m) → Bits (Fin m)} (hh : Net k h)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ m)
    (hw : ∀ x, (Wave.wrong (Wave.zeros (h x)):ℝ) ≤ 8*tol Z l (few x)) :
    ∃ (S : ComparatorNetwork m) (e π : Equiv.Perm (Fin m)), Fixed Z (2^l) F (pattern S e) ∧
      ∀ a, pattern S e a = rotate π (Wave.zeros (h (word a))) := by
  obtain ⟨S,u,_,hu⟩ := hh.compile
  have ha : Approx Z (2^l) (pattern S u) := by
    constructor
    · intro a
      rw [hu,Z.mu_dy]; push_cast
      apply (hw _).trans
      have hb := tol_hi Z l (few (word a))
      unfold Param.bulk at hb
      linarith
    intro a hs
    rw [hu,Z.mu_dy,Z.eps_dy]; push_cast
    rw [Z.mu_dy] at hs; push_cast at hs
    apply (hw _).trans
    rw [word_few,tol,if_pos (by linarith : (Wave.pop a:ℝ) ≤ Z.r0^2*2^l/16)]
    unfold Param.thin
    exact le_of_eq (by ring)
  obtain ⟨π,hπ⟩ := ha.repair (monotone_pattern _ _) (pattern_card _ _) hf hl
  have he : pattern S (π.trans u) = fun a => rotate π (pattern S u a) := by
    funext a; ext i; simp [pattern]
  exact ⟨S,π.trans u,π,by rw [he]; exact hπ,fun a => by rw [he]; simp only [hu]⟩

end
end AKS701.Pulse

/-! ## Pulse: Physical -/

/-! Transfer of the all-word estimate to staggered symbolic rank signals. -/
namespace AKS701.Pulse
open Law Finset Circuit
open Wave (word mask rotate)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {Z : Param} {m n d a l k j s u t F : ℕ}

theorem local_output {h : Bits (Fin m) → Bits (Fin m)} (hh : Net k h)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ m)
    (hw : ∀ x, (Wave.wrong (Wave.zeros (h x)):ℝ) ≤ 8*tol Z l (few x))
    (x y : Fin m → Key n) (he : ∀ p b, readBits y p b = h (readBits x p b)) :
    ∃ z : Packet n, bagOf y = ↑z ∧ Local Z (2^l) F z := by
  obtain ⟨S,e,π,hfix,hπ⟩ := pattern_fix hh hf hl hw
  refine ⟨List.ofFn (y ∘ π),?_,hfix.transfer x (y ∘ π) hl ?_⟩
  · rw [← bag_eq]
    exact (Equiv.sum_comp π (fun i => ({y i}:Data n))).symm
  intro p b
  rw [hπ,← bits_mask,← he,bits_mask,word_zeros]
  ext i; simp [mask]

theorem label (M : Data n) : ∃ x : Fin M.card → Key n, bagOf x = M := by
  let x : Fin M.card → Key n := fun i => M.toList.get (Fin.cast (by simp : M.card = M.toList.length) i)
  have hx : List.ofFn x = M.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'; simp [x]
  exact ⟨x,by rw [bag_eq,hx,Multiset.coe_toList]⟩

theorem staggered (ho : OrderingTest φ₀) (hc : Z.cut ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : x.live.card ≤ 2*2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    {f : Bits (Fin x.D.card) → Bits (Fin x.D.card)}
    {g : Bits (Fin x.U.card) → Bits (Fin x.U.card)}
    (hd : Ready Z l k f) (ha : Ready Z l j g)
    (hs : s+k+Z.polar ≤ t) (hu : u+j+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  let A := Fin x.D.card ⊕ Fin x.U.card
  have hA : Fintype.card A = x.live.card := by
    simp [A,Fintype.card_sum,Cell.live]
  letI : Nonempty (Fin x.D.card ⊕ Fin x.U.card) := Fintype.card_pos_iff.mp (hm.trans_eq hA.symm)
  obtain ⟨h,hh,hw⟩ := joint_order ho hc hA hv hd ha
  obtain ⟨D,hD⟩ := label x.D
  obtain ⟨U,hU⟩ := label x.U
  obtain ⟨y,hy,ey⟩ := both_build hd.net ha.net D U (s := s) (u := u) (t := t-Z.polar)
    (by omega) (by omega)
  rw [hD,hU] at hy
  obtain ⟨z,hz,ez⟩ := hh.build y (t-Z.polar)
  rw [Nat.sub_add_cancel (by omega : Z.polar ≤ t)] at hz
  let i : A ≃ Fin x.live.card := Fintype.equivOfCardEq (by rw [hA,Fintype.card_fin])
  let X := Sum.elim D U ∘ i.symm
  have he (p : Input n) (b : ℕ) : readBits X p b ∘ i = readBits (Sum.elim D U) p b := by
    ext v; simp [readBits,X]
  obtain ⟨v,hv',hv''⟩ := local_output (((both_net hd.net ha.net).seq hh).pre i) hf hl
    (fun w => by simpa only [few_perm] using hw (w ∘ i)) X z
    (fun p b => by rw [ez,ey,he]; rfl)
  rw [hv'] at hz
  exact ⟨v,hy.trans hz,hv''⟩

structure Tests : Prop where
  comp : CompressionTest θ₀
  order : OrderingTest φ₀

theorem starter (H : Tests) (hc : Z.wide ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : x.live.card ≤ 2*2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    (hs : s+Z.full+Z.polar ≤ t) (hu : u+Z.full+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  have hv' := hv
  rw [Cell.live,Multiset.card_add] at hv'
  obtain ⟨f,hf'⟩ := prepare H.comp (Or.inl rfl : Mode Z l Z.full x.D.card) hc (by omega)
  obtain ⟨g,hg'⟩ := prepare H.comp (Or.inl rfl : Mode Z l Z.full x.U.card) hc (by omega)
  exact staggered H.order (Z.cut_le.trans hc) x hm hv hf hl hf' hg' hs hu

theorem ongoing (H : Tests) (hc : Z.cut ≤ l)
    (x : Cell n) (hm : 0 < x.live.card) (hv : x.live.card ≤ 2*2^l)
    (hf : F = 0 ∨ Z.g*F = 2^l) (hl : 2*F ≤ x.live.card)
    (hd : 8*Z.b*x.D.card ≤ 2^l)
    (hs : s+Z.fast+Z.polar ≤ t) (hu : u+Z.full+Z.polar ≤ t)
    (hb : l < Z.wide → u+196*Z.block+Z.polar ≤ t) :
    ∃ z : Packet n, Build (x.atTimes s u) (stamp t z) ∧ Local Z (2^l) F z := by
  have hv' := hv
  rw [Cell.live,Multiset.card_add] at hv'
  have ha : Mode Z l Z.fast x.D.card := Or.inr ⟨rfl,by simpa using Z.small_volume hd⟩
  obtain ⟨f,hf'⟩ := prepare H.comp ha hc (by omega)
  by_cases hw : Z.wide ≤ l
  · obtain ⟨g,hg'⟩ := prepare H.comp (Or.inl rfl : Mode Z l Z.full x.U.card) hw (by omega)
    exact staggered H.order hc x hm hv hf hl hf' hg' hs hu
  obtain ⟨g,hg'⟩ := columns Z (by unfold Param.cut at hc; omega : Z.block ≤ l)
    (by omega : x.U.card ≤ 2*2^l)
  exact staggered H.order hc x hm hv hf hl hf' hg' hs (hb (by omega))

end
end AKS701.Pulse

/-! ## Pulse: Receiver -/

/-! Actual local operations for each of the three size intervals. -/
namespace AKS701.Pulse
open Circuit
noncomputable section
set_option maxHeartbeats 1400000
variable {Z : Param} {d t i n F : ℕ}

def Small (Z : Param) (d t i : ℕ) := (lc Z d t i).toNat < Z.cut

theorem receive (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : x.live.card ≤ 2*cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D) (hw : t ≠ 1 → 8*Z.b*x.D.card ≤ cap Z d t i)
    (hf : F = 0 ∨ Z.g*F = cap Z d t i) (hl : 2*F ≤ x.live.card) :
    ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) y) ∧ Local Z (cap Z d t i) F y ∧ (Small Z d t i → Ordered y) := by
  obtain ⟨hs,hu,h₁,he,hb⟩ := times h ha
  have hm := ht
  let L := (lc Z d t i).toNat
  have hfit := Z.up_fit
  by_cases hc : Small Z d t i
  · have hvol : x.live.card ≤ 2^(L+1) := by rw [pow_succ']; exact hv
    have hh : L+1 ≤ Z.down := (show L+1 ≤ Z.cut from hc).trans Z.sizes.2.2.1
    have hh' := he hc
    obtain ⟨y,ho,hbuild⟩ := Wave.exact_receiver x (hd hc) hvol
      (s := fromTop Z d t i) (u := fromBot Z d t i) (t := clock Z d t i)
      (by omega) (by unfold L; omega)
    have hl' : x.live.card = y.length := by simpa [Cell.live] using hbuild.two_size
    exact ⟨y,hbuild,ordered_local ho hf (hl.trans_eq hl'),fun _ => ho⟩
  have hh : Z.cut ≤ L := le_of_not_gt hc
  suffices ∃ y : Packet n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (clock Z d t i) y) ∧ Local Z (cap Z d t i) F y by
    obtain ⟨y,hbuild,hlocal⟩ := this
    exact ⟨y,hbuild,hlocal,fun h => (hc h).elim⟩
  by_cases hfirst : t = 1
  · have hlarge : Z.wide ≤ L := by
      subst t
      obtain rfl : i = 1 := by have := start_boundary Z h.large; unfold On at ha; omega
      exact first_large Z h.large
    have := h₁ hfirst
    exact starter H hlarge x hm hv hf hl (by omega) (by omega)
  exact ongoing H hh x hm hv hf hl (hw hfirst) (by unfold Param.down at hs; omega)
    (by omega) (fun hlt => by rw [add_assoc]; exact hb hh hlt)

theorem splitter (H : Tests) (h : Window Z d t) (ha : On Z d t i) (x : Cell n)
    (hv : x.live.card ≤ 2*cap Z d t i) (ht : 0 < x.live.card)
    (hd : Small Z d t i → Sliced 1 x.D)
    (hw : t ≠ 1 → 8*Z.b*x.D.card ≤ cap Z d t i) (l : Fin Z.b → ℕ)
    (hs : fringe Z d t i+(∑ j, l j)+fringe Z d t i = x.live.card) :
    ∃ v : Out Z n, Build (x.atTimes (fromTop Z d t i) (fromBot Z d t i))
      (stamp (send Z d t i) v.all) ∧ CutOutput v Z (cap Z d t i) (fringe Z d t i) l (Small Z d t i) := by
  obtain ⟨y,hb,hc,ho⟩ := receive H h ha x hv ht hd hw (fringe_spec ha) (by omega)
  have hl : x.live.card = y.length := by simpa [Cell.live] using hb.two_size
  obtain ⟨v,he,hv'⟩ := readout hc ho l (hs.trans hl)
  exact ⟨v,by rw [he]; exact hb,hv'⟩
end
end AKS701.Pulse
