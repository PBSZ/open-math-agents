import OMAStatements.S_oeis_a227637

/-!
# OEIS A227637

Use the last row and two strict column comparisons as a state. Reading
an output digit keeps *all* possible successor states. This counts a
pattern only once even when many input matrices give the same pattern.

The subset construction follows the automaton approach described by
Mahmoud Fouani (https://gist.github.com/mahmoud-fouani/92705c1285095ce89d13da082f7013c3).
The transition certificate and its connection to the list enumeration
are checked below. The recurrence starts at index seven.
-/

namespace A227637

open OMA.S_oeis_a227637

abbrev Flags := Bool × Bool
abbrev Node := ℕ × Flags

def allowed (f : Flags) (r : ℕ) : Prop :=
  (f.1 = true ∨ bit r 0 ≤ bit r 1) ∧ (f.2 = true ∨ bit r 1 ≤ bit r 2)

instance (f : Flags) (r : ℕ) : Decidable (allowed f r) := by
  unfold allowed
  infer_instance

def update (f : Flags) (r : ℕ) : Flags :=
  (f.1 || decide (bit r 0 < bit r 1), f.2 || decide (bit r 1 < bit r 2))

def valid : Flags → List ℕ → Prop
  | _, [] => True
  | f, r :: rs => allowed f r ∧ valid (update f r) rs

def readCol (rs : List ℕ) (j a : ℕ) := rs.foldl (fun x r => 2*x + bit r j) a

/-- Once two column prefixes differ, no suffix can reverse their order. -/
lemma col_iff (rs : List ℕ) (a b c : ℕ) :
    (readCol rs 0 a ≤ readCol rs 1 b ∧ readCol rs 1 b ≤ readCol rs 2 c) ↔
    a ≤ b ∧ b ≤ c ∧ valid (decide (a < b), decide (b < c)) rs := by
  induction rs generalizing a b c with
  | nil => simp [readCol, valid]
  | cons r rs ih =>
    have bound (j : ℕ) : bit r j < 2 := Nat.mod_lt _ (by decide)
    have h0 := bound 0
    have h1 := bound 1
    have h2 := bound 2
    change (readCol rs 0 (2*a + bit r 0) ≤ readCol rs 1 (2*b + bit r 1) ∧
      readCol rs 1 (2*b + bit r 1) ≤ readCol rs 2 (2*c + bit r 2)) ↔ _
    rw [ih, valid]
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · have hu : update (decide (a < b), decide (b < c)) r =
            (decide (2*a + bit r 0 < 2*b + bit r 1),
             decide (2*b + bit r 1 < 2*c + bit r 2)) := by
          apply Prod.ext <;> apply Bool.eq_iff_iff.mpr <;>
            simp only [update, Bool.or_eq_true, decide_eq_true_eq] <;> omega
        rw [hu]
        simp only [allowed, decide_eq_true_eq]
        grind
      · simp [hbc, show ¬ 2*b + bit r 1 ≤ 2*c + bit r 2 by omega]
    · simp [hab, show ¬ 2*a + bit r 0 ≤ 2*b + bit r 1 by omega]

def children (q : Node) : List Node :=
  (((List.range 8).drop q.1).filter fun r => decide (allowed q.2 r)).map
    fun r => (r, update q.2 r)

def digit (r s : ℕ) := blockValue r s 0 + 2 * blockValue r s 1

def step (S : List Node) (d : ℕ) : List Node :=
  (S.flatMap fun q => (children q).filter fun p => decide (digit q.1 p.1 = d)).dedup

def start := children (0, false, false)

def accepts (S : List Node) (n v : ℕ) : Prop :=
  ∃ q ∈ S, ∃ rs ∈ binaryRows n q.1, valid q.2 rs ∧ pattern (q.1 :: rs) = v

lemma mem_children (p q : Node) :
    p ∈ children q ↔ p.1 ∈ (List.range 8).drop q.1 ∧
      allowed q.2 p.1 ∧ p.2 = update q.2 p.1 := by
  rcases p with ⟨r, f⟩
  simp [children, and_assoc, eq_comm]

lemma mem_step (p : Node) (S : List Node) (d : ℕ) :
    p ∈ step S d ↔ ∃ q ∈ S, p ∈ children q ∧ digit q.1 p.1 = d := by
  simp [step]

lemma mem_rows (rs : List ℕ) (n lo : ℕ) :
    rs ∈ binaryRows (n+1) lo ↔
      ∃ r ∈ (List.range 8).drop lo, ∃ t ∈ binaryRows n r, r :: t = rs := by
  simp [binaryRows]

def codes (n : ℕ) :=
  ((binaryRows (n+1) 0).filter fun a =>
    decide (column a 0 ≤ column a 1) && decide (column a 1 ≤ column a 2)).map pattern

lemma initial (n v : ℕ) : v ∈ codes n ↔ accepts start n v := by
  have ord (rs : List ℕ) :
      (column rs 0 ≤ column rs 1 ∧ column rs 1 ≤ column rs 2) ↔
      valid (false, false) rs := by
    simpa [readCol, column] using col_iff rs 0 0 0
  simp only [codes, List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    ord, mem_rows, accepts, start, mem_children]
  constructor
  · rintro ⟨_, ⟨⟨r, hr, t, ht, rfl⟩, hv⟩, he⟩
    rw [valid] at hv
    exact ⟨(r, update (false, false) r), ⟨hr, hv.1, rfl⟩, t, ht, hv.2, he⟩
  · rintro ⟨⟨r, f⟩, ⟨hr, ha, hf⟩, t, ht, hv, he⟩
    change f = update (false, false) r at hf
    subst f
    exact ⟨r :: t, ⟨⟨r, hr, t, ht, rfl⟩, by rw [valid]; exact ⟨ha, hv⟩⟩, he⟩

lemma split_pattern (r s : ℕ) (rs : List ℕ) :
    pattern (r :: s :: rs) % 4 = digit r s ∧
    pattern (r :: s :: rs) / 4 = pattern (s :: rs) := by
  have h (j : ℕ) : blockValue r s j ≤ 1 := by
    simp only [blockValue]
    split <;> decide
  have h0 := h 0
  have h1 := h 1
  rw [pattern]
  unfold digit
  omega

def strip (xs : List ℕ) (d : ℕ) :=
  xs.filterMap fun v => if v % 4 = d then some (v / 4) else none

lemma residual (xs : List ℕ) (S : List Node) (n d v : ℕ)
    (h : ∀ u, u ∈ xs ↔ accepts S (n+1) u) :
    v ∈ strip xs d ↔ accepts (step S d) n v := by
  simp only [strip, List.mem_filterMap, h, accepts, mem_rows, mem_step,
    mem_children, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨q, hq, _, ⟨r, hr, t, ht, rfl⟩, hv, rfl⟩, hd, he⟩
    rw [valid] at hv
    rw [(split_pattern _ _ _).1] at hd
    rw [(split_pattern _ _ _).2] at he
    exact ⟨(r, update q.2 r), ⟨q, hq, ⟨hr, hv.1, rfl⟩, hd⟩, t, ht, hv.2, he⟩
  · rintro ⟨⟨r, f⟩, ⟨q, hq, ⟨hr, ha, hf⟩, hd⟩, t, ht, hv, he⟩
    change f = update q.2 r at hf
    subst f
    exact ⟨pattern (q.1 :: r :: t),
      ⟨q, hq, r :: t, ⟨r, hr, t, ht, rfl⟩, by rw [valid]; exact ⟨ha, hv⟩, rfl⟩,
      (split_pattern _ _ _).1.trans hd, (split_pattern _ _ _).2.trans he⟩

def ways : ℕ → List Node → ℤ
  | 0, S => if S.isEmpty then 0 else 1
  | n+1, S => ∑ d ∈ Finset.range 4, ways n (step S d)

lemma distinct_succ (n : ℕ) (xs : List ℕ) :
    distinct (n+1) xs = ∑ d ∈ Finset.range 4, distinct n (strip xs d) := by
  cases xs with
  | nil =>
    have h : ∀ k, distinct k [] = 0 := by intro k; cases k <;> simp [distinct]
    simp [strip, h]
  | cons => rw [distinct]; rfl

/-- Membership, rather than the number of paths giving a code, determines the count. -/
lemma ways_eq (n : ℕ) (xs : List ℕ) (S : List Node)
    (h : ∀ v, v ∈ xs ↔ accepts S n v) : (distinct n xs : ℤ) = ways n S := by
  induction n generalizing xs S with
  | zero =>
    have hempty : xs = [] ↔ S = [] := by
      rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
      simp only [h, accepts, binaryRows, List.mem_singleton, exists_eq_left, valid,
        pattern, true_and]
      grind
    simp [distinct, ways, hempty]
  | succ n ih =>
    rw [distinct_succ, ways, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d _ => ih _ _ (residual xs S n d · h)

lemma seq_eq (n : ℕ) (hn : n ≠ 0) : sequence n = ways n start := by
  rw [OMA.S_oeis_a227637.sequence, if_neg hn]
  exact ways_eq n (codes n) start (initial n)

/- The twelve reachable subsets. Each triple gives the row and the strict
   comparison flags for columns 0/1 and 1/2, in that order. The order in
   each list matches List.dedup, which keeps the last copy of each node. -/
inductive State where
  | init | a | dead | b | c | d | e | f | g | h | i | j

open State

def node (r u v : ℕ) : Node := (r, decide (u = 1), decide (v = 1))

def nodes : State → List Node
  | init => [node 0 0 0, node 1 0 1, node 3 1 0, node 7 0 0]
  | a => [node 0 0 0, node 1 0 1, node 2 1 1, node 3 1 1, node 6 0 1,
          node 7 0 1, node 3 1 0, node 4 1 0, node 7 1 0, node 7 0 0]
  | dead => []
  | b => [node 5 1 1]
  | c => [node 0 0 0, node 1 0 1, node 2 1 1, node 3 1 1, node 4 1 1,
          node 6 1 1, node 7 1 1, node 6 0 1, node 7 0 1, node 3 1 0,
          node 4 1 0, node 5 1 1, node 7 1 0, node 7 0 0]
  | d => [node 7 1 0]
  | e => [node 3 1 1, node 7 1 1, node 7 0 1, node 5 1 1]
  | f => [node 6 1 1, node 7 1 1]
  | g => [node 7 1 0, node 6 1 1, node 7 1 1]
  | h => [node 3 1 1, node 4 1 1, node 6 1 1, node 7 1 1, node 7 0 1,
          node 5 1 1]
  | i => [node 7 1 1]
  | j => [node 5 1 1, node 7 1 1]

/-- Successors for digits 0, 1 and 2. Digit 3 always fails. -/
def edges : State → State × State × State
  | init => (a, dead, b)
  | a => (c, d, e)
  | dead => (dead, dead, dead)
  | b => (b, f, dead)
  | c => (c, g, e)
  | d => (d, dead, dead)
  | e => (h, f, b)
  | f => (f, dead, i)
  | g => (g, dead, i)
  | h => (h, f, j)
  | i => (i, dead, dead)
  | j => (j, f, dead)

lemma start_eq : start = nodes init := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma certificate (q : State) :
    step (nodes q) 0 = nodes (edges q).1 ∧
    step (nodes q) 1 = nodes (edges q).2.1 ∧
    step (nodes q) 2 = nodes (edges q).2.2 ∧
    step (nodes q) 3 = nodes dead := by
  cases q <;> decide +kernel

def count : ℕ → State → ℤ
  | 0, q => if (nodes q).isEmpty then 0 else 1
  | n+1, q => count n (edges q).1 + count n (edges q).2.1 + count n (edges q).2.2

lemma dead_zero (n : ℕ) : count n dead = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, edges, ih]

lemma ways_count (n : ℕ) (q : State) : ways n (nodes q) = count n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := certificate q
    rw [ways, count]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1, h2, h3,
      ih, dead_zero, add_zero]

lemma seq_count (n : ℕ) (hn : n ≠ 0) : sequence n = count n init := by
  rw [seq_eq n hn, start_eq, ways_count]

/- Expanding the first seven steps leaves the counts for arbitrary length k
    as indeterminates. Their coefficients cancel in the fifth difference. -/
set_option maxHeartbeats 2000000 in
lemma recurrence (k : ℕ) :
    sequence (k+7) = 5*sequence (k+6) - 10*sequence (k+5) + 10*sequence (k+4)
      - 5*sequence (k+3) + sequence (k+2) := by
  simp (disch := omega) only [seq_count]
  simp only [count, edges, dead_zero]
  ring

lemma small :
    sequence 0 = 0 ∧ sequence 1 = 2 ∧ sequence 2 = 5 ∧ sequence 3 = 11 ∧
    sequence 4 = 23 ∧ sequence 5 = 44 ∧ sequence 6 = 78 := by
  refine ⟨rfl, ?_⟩
  simp (disch := omega) only [seq_count]
  decide +kernel

lemma gf (n : ℕ) :
    lag 0 n - 5*lag 1 n + 10*lag 2 n - 10*lag 3 n + 5*lag 4 n - lag 5 n = numerator n := by
  by_cases hn : n < 7
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := small
    interval_cases n <;> norm_num [lag, numerator, h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [lag, numerator, if_pos, if_neg, Nat.add_sub_assoc]
    change sequence (k+7) - 5*sequence (k+6) + 10*sequence (k+5) -
      10*sequence (k+4) + 5*sequence (k+3) - sequence (k+2) = 0
    rw [recurrence]
    ring

end A227637

theorem OMA.solution : type_of% @OMA.S_oeis_a227637.main := by
  exact ⟨A227637.gf, A227637.recurrence⟩
