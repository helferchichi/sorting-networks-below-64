import AKS.Sort.ZeroOne
import AKS.Sort.Depth
import Mathlib.Tactic

/-! Greedy depth really is a bound on the number of disjoint parallel
layers. Insert each new gate in its assigned layer, commuting it through
the previously scheduled gates that touch neither of its wires. -/
namespace AKS701.Layers
variable {n z m D : ℕ} {α : Type*} [LinearOrder α]
abbrev Rows (n : ℕ) := List (List (Comparator n))

def Fits (t : Fin n → ℕ) : ℕ → Rows n → Prop
  | _, [] => True
  | k, l::L => IsParallelLayer l ∧ (∀ a ∈ l, k < t a.i ∧ k < t a.j) ∧ Fits t (k+1) L

theorem commute {a b : Comparator n} (h : ¬ a.overlaps b) (v : Fin n → α) :
    b.apply (a.apply v) = a.apply (b.apply v) := by
  simp only [Comparator.overlaps,not_or] at h
  have h₁ := h.1
  have h₂ := h.2.1
  have h₃ := h.2.2.1
  have h₄ := h.2.2.2
  funext k
  simp only [Comparator.apply,h₁,h₂,h₃,h₄,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,↓reduceIte]
  split_ifs <;> grind

theorem pass {a : Comparator n} {L : List (Comparator n)} (h : ∀ b ∈ L, ¬a.overlaps b)
    (v : Fin n → α) :
    L.foldl (fun x c => c.apply x) (a.apply v) = a.apply (L.foldl (fun x c => c.apply x) v) := by
  induction L generalizing v with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons,List.foldl_cons,commute (h b (by simp))]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) _

variable {t u : Fin n → ℕ} {L : Rows n}
theorem Fits.later (hf : Fits t z L) (ht : t ≤ u) : Fits u z L := by
  induction L generalizing z with
  | nil => trivial
  | cons l L ih =>
    rw [Fits] at hf ⊢
    exact ⟨hf.1,fun a ha => ⟨(hf.2.1 a ha).1.trans_le (ht _),
      (hf.2.1 a ha).2.trans_le (ht _)⟩,ih hf.2.2⟩

theorem Fits.parallel (hf : Fits t z L) : ∀ l ∈ L, IsParallelLayer l := by
  induction L generalizing z with
  | nil => simp
  | cons l L ih =>
    rw [Fits] at hf
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hf.1
    · exact ih hf.2.2 _ ha

theorem Fits.free (hf : Fits t z L) {a : Comparator n} (hi : t a.i ≤ z) (hj : t a.j ≤ z) :
    ∀ b ∈ L.flatten, ¬a.overlaps b := by
  induction L generalizing z with
  | nil => simp
  | cons l L ih =>
    rw [Fits] at hf
    intro b hb
    rw [List.flatten_cons,List.mem_append] at hb
    rcases hb with hb|hb
    · have he := hf.2.1 b hb
      unfold Comparator.overlaps
      rintro (e|e|e|e) <;> first | rw [e] at hi; omega | rw [e] at hj; omega
    · exact ih hf.2.2 (by omega) (by omega) b hb

def run (L : Rows n) (v : Fin n → α) := (ComparatorNetwork.mk L.flatten).exec v
def finish (t : Fin n → ℕ) (a : Comparator n) := max (t a.i) (t a.j) + 1
def update (t : Fin n → ℕ) (a : Comparator n) :=
  Function.update (Function.update t a.i (finish t a)) a.j (finish t a)

theorem update_ge (t : Fin n → ℕ) (a : Comparator n) : t ≤ update t a := by
  intro k
  simp only [update,Function.update_apply,finish]
  split_ifs <;> subst_vars <;> omega

theorem add_gate (hf : Fits t z L) (a : Comparator n)
    (hs : z < finish t a) (he : finish t a ≤ z+L.length) :
    ∃ L' : Rows n, L'.length = L.length ∧ Fits (update t a) z L' ∧
       ∀ v : Fin n → Bool, run L' v = a.apply (run L v) := by
  induction L generalizing z with
  | nil => simp at he; omega
  | cons l L ih =>
    have hm := hf.later (update_ge t a)
    rw [Fits] at hm
    by_cases h : finish t a = z+1
    · have hn := hf.free (a := a) (by unfold finish at h; omega) (by unfold finish at h; omega)
      refine ⟨(a::l)::L,rfl,?_,fun v => ?_⟩
      · rw [Fits]
        refine ⟨List.pairwise_cons.mpr ⟨fun b hb => hn b (by simp [hb]),hm.1⟩,?_,hm.2.2⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · simp [update,h,b.h.ne]
        · exact hm.2.1 b hb
      · change (a::(l::L).flatten).foldl (fun x c => c.apply x) v = _
        exact pass hn v
    · rw [Fits] at hf
      obtain ⟨K,hk,hk',hr⟩ := ih hf.2.2 (by omega) (by simp only [List.length_cons] at he; omega)
      refine ⟨l::K,by simp [hk],by rw [Fits]; exact ⟨hm.1,hm.2.1,hk'⟩,?_⟩
      intro v
      simp only [run,ComparatorNetwork.exec,List.flatten_cons,List.foldl_append]
      exact hr _

theorem depth_monotone (cs : List (Comparator n)) (t : Fin n → ℕ) (m : ℕ) :
    m ≤ (cs.foldl depthStep (t,m)).2 := by
  induction cs generalizing t m with
  | nil => exact le_rfl
  | cons a l ih =>
    exact (le_max_left m (finish t a)).trans (ih (update t a) _)

theorem schedule_aux (cs : List (Comparator n)) (hf : Fits t 0 L)
    (hd : (cs.foldl depthStep (t,m)).2 ≤ L.length) :
    ∃ K : Rows n, K.length = L.length ∧ (∀ l ∈ K, IsParallelLayer l) ∧
      ∀ v : Fin n → Bool, run K v = cs.foldl (fun x c => c.apply x) (run L v) := by
  induction cs generalizing L t m with
  | nil => exact ⟨L,rfl,hf.parallel,fun _ => rfl⟩
  | cons a l ih =>
    change (l.foldl depthStep (update t a,max m (finish t a))).2 ≤ L.length at hd
    have he := (le_max_right m (finish t a)).trans
      ((depth_monotone l (update t a) _).trans hd)
    obtain ⟨K,hk,hk',hr⟩ := add_gate hf a (by unfold finish; omega) (by omega)
    obtain ⟨R,hs,hs',hh⟩ := ih hk' (hd.trans_eq hk.symm)
    exact ⟨R,hs.trans hk,hs',fun v => by rw [hh,hr,List.foldl_cons]⟩

theorem schedule (G : ComparatorNetwork n) :
    ∃ K : Rows n, K.length = G.depth ∧ (∀ l ∈ K, IsParallelLayer l) ∧
      ∀ v : Fin n → Bool, run K v = G.exec v := by
  have hf (d z : ℕ) : Fits (fun _ : Fin n => 0) z (List.replicate d []) := by
    induction d generalizing z with
    | zero => simp [Fits]
    | succ d ih => simp [List.replicate_succ,Fits,IsParallelLayer,ih]
  obtain ⟨K,hk,hp,he⟩ := schedule_aux G.comparators (hf G.depth 0)
    (m := 0) (by rw [List.length_replicate]; exact le_rfl)
  have hempty (d : ℕ) : (List.replicate d ([] : List (Comparator n))).flatten = [] := by
    induction d <;> simp [List.replicate_succ, *]
  exact ⟨K,by simpa using hk,hp,fun v => by rw [he]; simp [run,hempty,ComparatorNetwork.exec]⟩

universe u
/-- No reference to the depth fold in the conclusion. -/
theorem disjoint_sorter {G : ComparatorNetwork n} (hs : ComparatorNetwork.Sorts.{0} G) :
    ∃ K : Rows n, K.length = G.depth ∧ (∀ l ∈ K, IsParallelLayer l) ∧
      ComparatorNetwork.Sorts.{u} ⟨K.flatten⟩ := by
  obtain ⟨K,hk,hp,he⟩ := schedule G
  refine ⟨K,hk,hp,zero_one_principle _ ?_⟩
  intro v
  change Monotone (run K v)
  rw [he]
  exact hs Bool v
end AKS701.Layers
