import OMAStatements.S_mo_131787

/-!
A meet-closed tree can be extended by a new vertex x and at most
one further vertex: the deepest meet of x with the old tree.
This constructs a small closed superset for all the iterates at once.
-/

namespace Tree131787
open Finset OMA.S_mo_131787
variable {α : Type} [SemilatticeInf α] [DecidableEq α]

def ClosedUnderMeet (T : Finset α) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, a ⊓ b ∈ T

lemma extend (chain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x))
    (T : Finset α) (ht : T.Nonempty) (cl : ClosedUnderMeet T) (x : α) :
    ∃ p, ClosedUnderMeet (insert x (insert p T)) := by
  obtain ⟨y, hy, hmax⟩ := T.exists_maximalFor (fun z => x ⊓ z) ht
  have cmp {a b t : α} (ha : a ≤ t) (hb : b ≤ t) : a ≤ b ∨ b ≤ a :=
    (chain t).total (Set.mem_Iic.mpr ha) (Set.mem_Iic.mpr hb)
  have hit (z : α) (hz : z ∈ T) : x ⊓ z ∈ insert (x ⊓ y) T := by
    have le : x ⊓ z ≤ x ⊓ y := by
      rcases cmp (t := x) (a := x ⊓ z) (b := x ⊓ y) inf_le_left inf_le_left with e | e
      · exact e
      · exact hmax hz e
    rw [mem_insert]
    rcases cmp (t := y) (a := x ⊓ y) (b := y ⊓ z) inf_le_right inf_le_left with e | e
    · exact Or.inl (le_antisymm le (le_inf inf_le_left (e.trans inf_le_right)))
    · have eq : x ⊓ z = y ⊓ z :=
        le_antisymm (le_inf (le.trans inf_le_right) inf_le_right)
          (le_inf (e.trans inf_le_left) inf_le_right)
      exact Or.inr (eq.symm ▸ cl y hy z hz)
  have mid : ClosedUnderMeet (insert (x ⊓ y) T) := by
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · simp
    · rw [inf_assoc]
      exact hit _ (cl _ hy _ hb)
    · rw [inf_comm a (x ⊓ y), inf_assoc]
      exact hit _ (cl _ hy _ ha)
    · exact mem_insert_of_mem (cl _ ha _ hb)
  have top (z : α) (hz : z ∈ insert (x ⊓ y) T) : x ⊓ z ∈ insert (x ⊓ y) T := by
    rcases mem_insert.mp hz with rfl | hz
    · rw [← inf_assoc, inf_idem]
      exact mem_insert_self _ _
    · exact hit z hz
  refine ⟨x ⊓ y, ?_⟩
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
  · simp
  · exact mem_insert_of_mem (top _ hb)
  · rw [inf_comm a b]
    exact mem_insert_of_mem (top _ ha)
  · exact mem_insert_of_mem (mid _ ha _ hb)

lemma cover (chain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    ∃ T : Finset α, S ⊆ T ∧ ClosedUnderMeet T ∧ T.card ≤ 2 * S.card - 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [ClosedUnderMeet]
  | @insert x S hx ih =>
    obtain ⟨T, sub, cl, bound⟩ := ih
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨{x}, by simp, by simp [ClosedUnderMeet], by simp⟩
    obtain ⟨p, hp⟩ := extend chain T (h.mono sub) cl x
    refine ⟨insert x (insert p T), insert_subset_insert x (sub.trans (subset_insert p T)), hp, ?_⟩
    rw [card_insert_of_notMem hx]
    have := card_pos.mpr h
    have h₁ := card_insert_le p T
    have h₂ := card_insert_le x (insert p T)
    omega

lemma rounds {S T : Finset α} (sub : S ⊆ T) (cl : ClosedUnderMeet T) (m : ℕ) :
    lcaStep^[m] S ⊆ T := by
  induction m with
  | zero => exact sub
  | succ m ih =>
    rw [Function.iterate_succ_apply', lcaStep]
    apply union_subset ih
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
    exact cl a (ih (mem_product.mp hab).1) b (ih (mem_product.mp hab).2)

end Tree131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ chain S _ m
  obtain ⟨T, sub, cl, bound⟩ := Tree131787.cover chain S
  exact (Finset.card_le_card (Tree131787.rounds sub cl m)).trans bound
