import PEqualNP.Defs

-- The live-chain construction is adapted from L-meta-6341 and extended to counted NOT gates.
-- Each of three restrictions allows one gate to disappear from a circuit of size nine.
-- The layered replay checks all residual states under these three bounds.

namespace PEqualNP.Outside.L_meta_60617_aux

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

theorem build_mono {ops : α → α → Finset α} {goal : α} {k : ℕ} {s t : Finset α}
    (hsub : s ⊆ t) (h : build ops goal k s) : build ops goal k t := by
  induction k generalizing s t with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · exact Or.inl (ih hsub skip)
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih (Finset.insert_subset_insert z hsub) tail⟩

def liveChain (ops : α → α → Finset α) (goal : α) : List (α × α × α) → Finset α → Prop
  | [], s => s = {goal}
  | (a, b, z) :: gs, s =>
    a ∈ s ∧ b ∈ s ∧ a ≠ b ∧ z ∈ ops a b ∧ z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ liveChain ops goal gs (insert z rest)

theorem compress_chain {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ ∃ s ⊆ available, liveChain ops goal gs s := by
  induction k generalizing available with
  | zero =>
    exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨gs, hlen, s, hs, hrun⟩ := ih skip
      exact ⟨gs, Nat.le_succ_of_le hlen, s, hs, hrun⟩
    · obtain ⟨gs, hlen, t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨gs, Nat.le_succ_of_le hlen, t, sub, hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨(a, b, z) :: gs, Nat.succ_le_succ hlen, s, hs,
          by simp [s], by simp [s], hab, hz, fun h => hzout (hs h), rest, rfl, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem chain_to_build {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : build ops goal gs.length s := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [build, h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, _, rest, hs, tail⟩
    refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ (ih tail)⟩
    intro u hu
    rw [hs]
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_self u _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

theorem chain_card {ops : α → α → Finset α} {goal : α} {gs : List (α × α × α)} {s : Finset α}
    (h : liveChain ops goal gs s) : s.card ≤ gs.length + 1 := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, _, hout, rest, rfl, tail⟩
    have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
    have htail := ih tail
    rw [Finset.card_insert_of_notMem hzrest] at htail
    have h₁ := Finset.card_insert_le a (insert b rest)
    have h₂ := Finset.card_insert_le b rest
    simp only [List.length_cons]
    omega

theorem chain_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {gs : List (α × α × α)} {s : Finset α} (h : liveChain ops goal gs s) : ∃ w ∈ s, D w := by
  induction gs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hz, _, rest, rfl, tail⟩
    obtain ⟨w, hw, hD⟩ := ih tail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hops a b w hz hD with h | h
      · exact ⟨a, ha, h⟩
      · exact ⟨b, hb, h⟩
    · exact ⟨w, by simp [hw], hD⟩

end Live

abbrev W := BitVec 208
abbrev Half := BitVec 104

def top : W := BitVec.allOnes 208

def choices (m a b : W) : List W :=
  (if a = 0 then [m &&& ~~~b]
   else if b = 0 then [m &&& ~~~a]
   else [a &&& b, a ||| b]).filter (fun z => z != 0 && z != m)

abbrev ops (m a b : W) : Finset W := (choices m a b).toFinset

theorem choices_comm (m a b : W) : ops m a b = ops m b a := by
  ext z
  simp only [ops, choices, List.mem_toFinset, List.mem_filter]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [ha, hb, ite_true, ite_false, List.mem_cons, List.mem_nil_iff, or_false,
      BitVec.and_comm, BitVec.or_comm]

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bit (k : Fin 208) (w : W) : Bool := w[k.val]

theorem bit_top (k : Fin 208) : bit k top = true :=
  BitVec.getElem_allOnes k.val k.isLt

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def possible (ws : List W) (z : W) : Prop :=
  z = 0 ∨ z = top ∨ z ∈ ws ∨
    (∃ a ∈ ws, z = ~~~a) ∨
    (∃ a ∈ ws, ∃ b ∈ ws, z = a &&& b ∨ z = a ||| b)

private theorem read_bit (ws : List W) (i : Nat) (k : Fin 208) :
    (ws.map (bit k)).getD i false = bit k (ws.getD i 0) := by
  by_cases h : i < ws.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (ws : List W) (i : Nat) : ws.getD i 0 = 0 ∨ ws.getD i 0 ∈ ws := by
  by_cases h : i < ws.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem possible_atom {ws : List W} {a : W} (ha : a = 0 ∨ a ∈ ws) :
    possible ws a := ha.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))

private theorem possible_not {ws : List W} {a : W} (ha : a = 0 ∨ a ∈ ws) :
    possible ws (~~~a) := by
  rcases ha with rfl | ha
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))

private theorem possible_pair {ws : List W} {a b : W} (ha : a = 0 ∨ a ∈ ws)
    (hb : b = 0 ∨ b ∈ ws) : possible ws (a &&& b) ∧ possible ws (a ||| b) := by
  rcases ha with rfl | ha
  · exact ⟨Or.inl (by simp), by simpa using possible_atom hb⟩
  rcases hb with rfl | hb
  · exact ⟨Or.inl (by simp), by simpa using possible_atom (Or.inr ha)⟩
  exact
    ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, Or.inl rfl⟩))),
      Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, Or.inr rfl⟩)))⟩

set_option maxRecDepth 2000 in
theorem gate_table (ws : List W) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (ws.map (bit k)) g = (ws ++ [z]).map (bit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨top, Or.inr (Or.inl rfl), by simp [step, GateOp.eval, bit_top]⟩
    · exact ⟨0, Or.inl rfl, by simp [step, GateOp.eval, bit]⟩
    · exact ⟨top, Or.inr (Or.inl rfl), by simp [step, GateOp.eval, bit_top]⟩
  | cons i tail =>
    rcases hop with rfl | rfl | rfl
    · cases tail with
      | nil =>
        exact ⟨_, possible_atom (read_wire ws i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      | cons j args =>
        cases args with
        | cons => simp at hlen
        | nil =>
          exact ⟨_, (possible_pair (read_wire ws i) (read_wire ws j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
    · cases tail with
      | nil =>
        exact ⟨_, possible_atom (read_wire ws i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      | cons j args =>
        cases args with
        | cons => simp at hlen
        | nil =>
          exact ⟨_, (possible_pair (read_wire ws i) (read_wire ws j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
    · exact ⟨_, possible_not (read_wire ws i),
        by simp only [step, List.map_cons, read_bit]; simp [GateOp.eval, bit]⟩

def known (av : Finset W) (z : W) : Prop :=
  z ≠ 0 → z ≠ top → z ∈ av

def classified (av : Finset W) (z : W) : Prop :=
  known av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ ops top a b

theorem classify (av : Finset W) (ws : List W) (hw : ∀ w ∈ ws, known av w)
    (h0 : (0 : W) ∈ av) {z : W} (hz : possible ws z) : classified av z := by
  rcases hz with rfl | rfl | h | ⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, hab⟩
  · exact Or.inl (fun h => False.elim (h rfl))
  · exact Or.inl (fun _ h => False.elim (h rfl))
  · exact Or.inl (hw _ h)
  · by_cases h : a = 0
    · subst a
      exact Or.inl (fun _ h => False.elim (h (by decide)))
    by_cases ht : a = top
    · subst a
      exact Or.inl (fun h _ => False.elim (h (by decide)))
    by_cases h1 : ~~~a = 0
    · exact Or.inl (fun k => False.elim (k h1))
    by_cases h2 : ~~~a = top
    · exact Or.inl (fun _ k => False.elim (k h2))
    refine Or.inr ⟨0, h0, a, hw a ha h ht, Ne.symm h, ?_⟩
    simp only [ops, choices, if_pos rfl, ite_true, List.mem_toFinset, List.mem_filter,
      List.mem_singleton, Bool.and_eq_true, bne_iff_ne]
    exact ⟨BitVec.allOnes_and.symm, h1, h2⟩
  · have ha' := hw a ha
    have hb' := hw b hb
    by_cases h : a = 0
    · subst a
      rcases hab with rfl | rfl
      · exact Or.inl (fun h0 => False.elim (h0 (by simp)))
      · exact Or.inl (by simpa using hb')
    by_cases g : b = 0
    · subst b
      rcases hab with rfl | rfl
      · exact Or.inl (fun h0 => False.elim (h0 (by simp)))
      · exact Or.inl (by simpa using ha')
    by_cases ht : a = top
    · subst a
      rcases hab with rfl | rfl
      · exact Or.inl (by rw [top, BitVec.allOnes_and]; exact hb')
      · exact Or.inl (fun _ h => False.elim (h BitVec.allOnes_or))
    by_cases gt : b = top
    · subst b
      rcases hab with rfl | rfl
      · exact Or.inl (by rw [top, BitVec.and_allOnes]; exact ha')
      · exact Or.inl (fun _ h => False.elim (h BitVec.or_allOnes))
    by_cases eq : a = b
    · subst b
      rcases hab with rfl | rfl
      · exact Or.inl (by simpa using ha')
      · exact Or.inl (by simpa using ha')
    by_cases hz0 : z = 0
    · exact Or.inl (fun h => False.elim (h hz0))
    by_cases hzt : z = top
    · exact Or.inl (fun _ h => False.elim (h hzt))
    refine Or.inr ⟨a, ha' h ht, b, hb' g gt, eq, ?_⟩
    simp only [ops, choices, if_neg h, if_neg g, List.mem_toFinset, List.mem_filter,
      List.mem_cons, List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
    exact ⟨hab, hz0, hzt⟩

theorem compile (target : W) (hn0 : target ≠ 0) (hn1 : target ≠ top)
    (gs : List Gate) (out : Nat) (hg : ∀ g ∈ gs, legal g)
    (ws : List W) (av : Finset W) (hw : ∀ w ∈ ws, known av w) (h0 : (0 : W) ∈ av)
    (he : ∀ k, (gs.foldl step (ws.map (bit k))).getD out false = bit k target) :
    build (ops top) target gs.length av := by
  induction gs generalizing ws av with
  | nil =>
    have hval : ws.getD out 0 = target := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire ws out
    rw [hval] at hr
    exact hw _ (hr.resolve_left hn0) hn0 hn1
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table ws g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (ws ++ [z])
    have he' : ∀ k, (gs.foldl step ((ws ++ [z]).map (bit k))).getD out false = bit k target := by
      intro k
      simpa only [List.foldl_cons, hstep] using he k
    rcases classify av ws hw h0 hz with old | ⟨a, ha, b, hb, hab, hop⟩
    · refine Or.inl (fn av ?_ h0 he')
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hw u hu
      · simpa only [List.mem_singleton.mp hu] using old
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ (Finset.mem_insert_of_mem h0) he'⟩
      intro u hu h1 h2
      rcases List.mem_append.mp hu with hu | hu
      · exact Finset.mem_insert_of_mem (hw u hu h1 h2)
      · simp [List.mem_singleton.mp hu]

def forward (w : W) : Half := ((w >>> 104) &&& ~~~w).setWidth 104

def backward (w : W) : Half := ((~~~w >>> 104) &&& w).setWidth 104

def required (m : W) : Half := ((m >>> 104) &&& m).setWidth 104

def cover (sep : W → Half) (ws : List W) : Half :=
  ws.foldl (fun c w => c ||| sep w) 0

def hasCuts (m : W) (ws : List W) : Bool :=
  let need := required m
  let fwd := cover forward ws
  if ws.contains 0 then
    ((fwd ||| cover backward ws) &&& need) == need
  else (fwd &&& need) == need

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def keepChoices (a b : W) (rest : List W) : List (List W) :=
  [rest, a :: rest, b :: rest, a :: b :: rest]

def clip (m w : W) := m &&& w

def constantOn (m w : W) : Bool := clip m w == 0 || clip m w == m

def vanished (m w : W) : Bool := w != 0 && constantOn m w

def freeAt (m : W) (prior : List W) (z : W) : Bool :=
  constantOn m z || prior.any (fun x => clip m x == clip m z)

def zeroing (m : W) (ws : List W) : Nat := (ws.filter (vanished m)).length

abbrev Limits := List (W × Nat)
abbrev Frontier := Limits × List W

def charge (prior : List W) (z : W) (next : List W) : Limits → Option Limits
  | [] => some []
  | (m, k) :: ms =>
    let loss := if freeAt m prior z then 1 else 0
    if loss + zeroing m next ≤ k then
      (charge prior z next ms).map ((m, k - loss) :: ·)
    else none

def branches (m : W) (k : Nat) (grants : Limits) (ws : List W) : List Frontier :=
  (pairs ws).flatMap fun (a, b, rest) =>
    (choices m a b).flatMap fun z =>
      if ws.contains z then [] else
        (keepChoices a b rest).filterMap fun tail =>
          let next := z :: tail
          if next.length ≤ k + 1 && hasCuts m next then
            (charge ws z next grants).map (fun remaining => (remaining, next))
          else none

def replay (m goal : W) : Nat → Limits → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, grants, ws => ws == [goal] ||
      (branches m k grants ws).any fun c => replay m goal k c.1 c.2

def word (a b c d : Nat) : W :=
  BitVec.ofNat 52 a ++ BitVec.ofNat 52 b ++ BitVec.ofNat 52 c ++ BitVec.ofNat 52 d

def target (i j : Fin 6) : Bool :=
  (18221 : Nat).testBit (6 * min i.val j.val + max i.val j.val)

def positiveRows : List (Fin 6 × Fin 6) := [(0, 0), (0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (1, 4), (2, 2)]

def negativeRows : List (Fin 6 × Fin 6) := [(0, 1), (0, 4), (1, 1), (1, 5), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

def sample (k : Fin 208) : Fin 6 × Fin 6 :=
  if k.val < 104 then negativeRows.getD (k.val % 13) (0, 0)
  else positiveRows.getD ((k.val - 104) / 13) (0, 0)

def raw : List W := [(word 0 4503599627370495 1649468792835 1649468792835), (word 549755813887 0 7147698102285 7147698102285), (word 4503049871564799 67100672 61580168265840 61580168265840), (word 67100672 549688705024 501438513021840 501438513021840), (word 549688705024 0 1848504693837090 1848504693837090), (word 0 4503049871556608 3699208679397960 3699208679397960)]

def inputFrontier : List W := 0 :: raw

def exactGoal : W := (-1 : Half) ++ (0 : Half)

def m3 : W := (word 4503599560269823 4503049938665471 4002161114348655 4002161114348655)
def m4 : W := (word 4503049938665471 4503599627370495 2655094933533405 2655094933533405)
def m5 : W := (word 4503599627370495 549755813887 804390947972535 804390947972535)

def minorFrontier (m : W) : List W := (inputFrontier.map (clip m)).eraseDups

def fullGrants : Limits := [(m3, 1), (m4, 1), (m5, 1)]

theorem input_rows : ∀ k : Fin 208, raw.map (bit k) =
    List.ofFn (fun j : Fin 6 => decide (j = (sample k).1 ∨ j = (sample k).2)) := by
  decide +kernel

theorem target_rows : ∀ k : Fin 208, bit k exactGoal =
    target (sample k).1 (sample k).2 := by
  decide +kernel

def shape (m a b z : W) : Prop :=
  (a = 0 ∧ z = m &&& ~~~b) ∨
  (b = 0 ∧ z = m &&& ~~~a) ∨
  (a ≠ 0 ∧ b ≠ 0 ∧ (z = a &&& b ∨ z = a ||| b))

theorem mem_ops_iff {m a b z : W} :
    z ∈ ops m a b ↔ (shape m a b z ∧ z ≠ 0 ∧ z ≠ m) := by
  simp only [ops, choices, List.mem_toFinset, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne]
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst a
    subst b
    simp [shape]
  all_goals
    simp only [ha, hb, ite_true, ite_false, List.mem_singleton, List.mem_cons,
      List.mem_nil_iff, or_false, shape, ne_eq, ha, hb, not_true_eq_false, not_false_eq_true,
      false_and, true_and, false_or, or_false]

def project (m : W) (s : Finset W) : Finset W :=
  insert 0 ((s.image (clip m)).erase m)

def vanishing (m : W) (s : Finset W) : Nat :=
  (s.filter (fun w => vanished m w = true)).card

def Free (m : W) (s : Finset W) (z : W) : Prop :=
  clip m z = 0 ∨ clip m z = m ∨ clip m z ∈ s.image (clip m)

theorem freeAt_iff (m : W) (ws : List W) (z : W) :
    freeAt m ws z = true ↔ Free m ws.toFinset z := by
  simp only [freeAt, constantOn, Free, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ((h | h) | ⟨u, hu, e⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨u, hu, e⟩)
  · rintro (h | h | ⟨u, hu, e⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨u, hu, e⟩

theorem zeroing_eq (m : W) (ws : List W) (hn : ws.Nodup) :
    zeroing m ws = vanishing m ws.toFinset := by
  unfold zeroing vanishing
  rw [← List.toFinset_filter, List.toFinset_card_of_nodup (hn.filter _)]

theorem project_mono (m : W) {s t : Finset W} (h : s ⊆ t) : project m s ⊆ project m t := by
  unfold project
  exact Finset.insert_subset_insert _ (Finset.erase_subset_erase _ (Finset.image_subset_image h))

theorem project_member (m : W) {s : Finset W} {w : W}
    (hw : w ∈ s) (ht : clip m w ≠ m) : clip m w ∈ project m s :=
  Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht, Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩)

theorem project_next (m a b z : W) (r : Finset W) :
    project m (insert z r) ⊆ insert (clip m z) (project m (insert a (insert b r))) := by
  intro w hw
  simp only [project, Finset.mem_insert, Finset.mem_erase, Finset.mem_image] at hw ⊢
  rcases hw with rfl | ⟨ht, u, hu, rfl⟩
  · exact Or.inr (Or.inl rfl)
  rcases hu with rfl | hu
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨ht, u, Or.inr (Or.inr hu), rfl⟩)

theorem project_free (m a b z : W) (r : Finset W)
    (hz : Free m (insert a (insert b r)) z) :
    project m (insert z r) ⊆ project m (insert a (insert b r)) := by
  intro w hw
  have ins := Finset.mem_insert.mp (project_next m a b z r hw)
  rcases ins with rfl | h
  · rcases hz with hz | hz | hz
    · rw [hz]
      exact Finset.mem_insert_self _ _
    · have miss : clip m z ≠ m ∨ clip m z = 0 := by
        rcases Finset.mem_insert.mp hw with h | h
        · exact Or.inr h
        · exact Or.inl (Finset.mem_erase.mp h).1
      rcases miss with ne | eq
      · exact False.elim (ne hz)
      · rw [eq]
        exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hw with h | h
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, hz⟩)
  · exact h

theorem vanish_iff (m w : W) :
    vanished m w = true ↔ w ≠ 0 ∧ (clip m w = 0 ∨ clip m w = m) := by
  simp only [vanished, constantOn, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]

theorem vanish_false_of_nonconstant (m w : W) (h0 : clip m w ≠ 0) (h1 : clip m w ≠ m) :
    vanished m w = false :=
  Bool.eq_false_iff.mpr (fun h => ((vanish_iff m w).mp h).2.elim h0 h1)

theorem vanish_zero (m : W) : vanished m 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact ((vanish_iff m 0).mp h).1 rfl

theorem clip_and (m a b : W) : clip m (a &&& b) = clip m a &&& clip m b := by
  ext i hi
  simp only [clip, BitVec.getElem_and]
  cases m[i] <;> simp

theorem clip_or (m a b : W) : clip m (a ||| b) = clip m a ||| clip m b := by
  ext i hi
  simp only [clip, BitVec.getElem_and, BitVec.getElem_or]
  cases m[i] <;> simp

theorem clip_not (m a : W) : clip m (top &&& ~~~a) = m &&& ~~~(clip m a) := by
  ext i hi
  simp only [clip, top, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_allOnes]
  cases m[i] <;> simp

theorem clip_and_mask (m a : W) : m &&& clip m a = clip m a := by
  ext i hi
  simp only [clip, BitVec.getElem_and]
  cases m[i] <;> simp

theorem clip_or_mask (m a : W) : m ||| clip m a = m := by
  ext i hi
  simp only [clip, BitVec.getElem_or, BitVec.getElem_and]
  cases m[i] <;> simp

theorem clip_zero (m : W) : clip m 0 = 0 := BitVec.and_zero

theorem clip_both_vanish (m a b z : W) (hv : z ∈ ops top a b)
    (ha : vanished m a = true) (hb : vanished m b = true) : vanished m z = true := by
  obtain ⟨an, ha⟩ := (vanish_iff m a).mp ha
  obtain ⟨bn, hb⟩ := (vanish_iff m b).mp hb
  obtain ⟨sh, zn, _⟩ := mem_ops_iff.mp hv
  refine (vanish_iff m z).mpr ⟨zn, ?_⟩
  rcases sh with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, rfl | rfl⟩
  · exact (an rfl).elim
  · exact (bn rfl).elim
  · rw [clip_and]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · exact Or.inl BitVec.zero_and
    · exact Or.inl BitVec.zero_and
    · exact Or.inl BitVec.and_zero
    · exact Or.inr BitVec.and_self
  · rw [clip_or]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · exact Or.inl BitVec.zero_or
    · exact Or.inr BitVec.zero_or
    · exact Or.inr BitVec.or_zero
    · exact Or.inr BitVec.or_self

theorem paid_unary (m b : W) (n : m &&& ~~~(clip m b) ≠ 0)
    (t : m &&& ~~~(clip m b) ≠ m) :
    clip m b ≠ 0 ∧ clip m b ≠ m := by
  constructor
  · intro h
    apply t
    rw [h]
    exact BitVec.and_allOnes
  · intro h
    apply n
    rw [h]
    exact BitVec.and_not_self _

theorem paid_step (m a b z : W) (r : Finset W) (hop : z ∈ ops top a b)
    (hn : ¬ Free m (insert a (insert b r)) z) :
    vanished m a = false ∧ vanished m b = false ∧
      clip m a ≠ m ∧ clip m b ≠ m ∧ clip m a ≠ clip m b ∧
      clip m z ∈ ops m (clip m a) (clip m b) := by
  have nz : clip m z ≠ 0 := fun h => hn (Or.inl h)
  have nt : clip m z ≠ m := fun h => hn (Or.inr (Or.inl h))
  have na : clip m z ≠ clip m a := fun h =>
    hn (Or.inr (Or.inr (Finset.mem_image.mpr ⟨a, by simp, h.symm⟩)))
  have nb : clip m z ≠ clip m b := fun h =>
    hn (Or.inr (Or.inr (Finset.mem_image.mpr ⟨b, by simp, h.symm⟩)))
  have m0 : m ≠ 0 := by
    intro e
    apply nz
    rw [e]
    exact BitVec.zero_and
  have unary (x : W) (hz : z = top &&& ~~~x) :
      vanished m x = false ∧ clip m x ≠ 0 ∧ clip m x ≠ m ∧
        clip m z ∈ ops m 0 (clip m x) := by
    have e : clip m z = m &&& ~~~(clip m x) := hz ▸ clip_not m x
    have ⟨h0, ht⟩ := paid_unary m x (e ▸ nz) (e ▸ nt)
    exact ⟨vanish_false_of_nonconstant _ _ h0 ht, h0, ht,
      mem_ops_iff.mpr ⟨Or.inl ⟨rfl, e⟩, nz, nt⟩⟩
  rcases (mem_ops_iff.mp hop).1 with ⟨rfl, hz⟩ | ⟨rfl, hz⟩ | ⟨_, _, hz⟩
  · obtain ⟨bad, b0, bm, hv⟩ := unary b hz
    rw [clip_zero m]
    exact ⟨vanish_zero m, bad, Ne.symm m0, bm, Ne.symm b0, hv⟩
  · obtain ⟨bad, a0, am, hv⟩ := unary a hz
    rw [clip_zero m, choices_comm m (clip m a) 0]
    exact ⟨bad, vanish_zero m, am, Ne.symm m0, a0, hv⟩
  · have eq : clip m z = clip m a &&& clip m b ∨ clip m z = clip m a ||| clip m b := by
      rcases hz with rfl | rfl
      · exact .inl (clip_and _ _ _)
      · exact .inr (clip_or _ _ _)
    have az : clip m a ≠ 0 := by
      intro e
      rcases eq with e1 | e2
      · exact nz (by rw [e1, e]; exact BitVec.zero_and)
      · exact nb (by rw [e2, e]; exact BitVec.zero_or)
    have bz : clip m b ≠ 0 := by
      intro e
      rcases eq with e1 | e2
      · exact nz (by rw [e1, e]; exact BitVec.and_zero)
      · exact na (by rw [e2, e]; exact BitVec.or_zero)
    have am : clip m a ≠ m := by
      intro e
      rcases eq with e1 | e2
      · exact nb (by rw [e1, e]; exact clip_and_mask m b)
      · exact nt (by rw [e2, e]; exact clip_or_mask m b)
    have bm : clip m b ≠ m := by
      intro e
      rcases eq with e1 | e2
      · exact na (by rw [e1, e]; exact (BitVec.and_comm (clip m a) m).trans (clip_and_mask m a))
      · exact nt (by rw [e2, e]; exact (BitVec.or_comm (clip m a) m).trans (clip_or_mask m a))
    have ab : clip m a ≠ clip m b := by
      intro e
      rcases eq with e1 | e2
      · exact na (by rw [e1, ← e]; exact BitVec.and_self)
      · exact na (by rw [e2, ← e]; exact BitVec.or_self)
    exact ⟨vanish_false_of_nonconstant _ _ az am, vanish_false_of_nonconstant _ _ bz bm,
      am, bm, ab, mem_ops_iff.mpr ⟨Or.inr (Or.inr ⟨az, bz, eq⟩), nz, nt⟩⟩

private theorem filter_card_free {α : Type} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (a b z : α) (r : Finset α) (hn : z ∉ insert a (insert b r))
    (hz : P a → P b → P z) :
    ((insert a (insert b r)).filter P).card ≤ ((insert z r).filter P).card + 1 := by
  have hzr : z ∉ r := fun hr => hn (by simp [hr])
  let t := r.filter P
  have h1 := Finset.card_insert_le a t
  have h2 := Finset.card_insert_le b t
  have h3 := Finset.card_insert_le a (insert b t)
  have h4 : t.card ≤ (insert z t).card := Finset.card_le_card (Finset.subset_insert _ _)
  have hznot : z ∉ t := by simp [t, hzr]
  have h5 := Finset.card_insert_of_notMem hznot
  dsimp [t] at h1 h2 h3 h4 h5
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P z
  all_goals simp only [Finset.filter_insert, ha, hb, hc, ite_true, ite_false]
  all_goals try { exfalso; exact hc (hz ha hb) }
  all_goals omega

theorem projection {m g : W} {gs : List (W × W × W)} {s : Finset W}
    (g0 : clip m g ≠ 0) (gt : clip m g ≠ m) (h : liveChain (ops top) g gs s) :
    ∃ j, j + vanishing m s ≤ gs.length ∧ build (ops m) (clip m g) j (project m s) := by
  induction gs generalizing s with
  | nil =>
    change s = {g} at h
    subst s
    refine ⟨0, ?_, project_member m (by simp) gt⟩
    have hfalse := vanish_false_of_nonconstant m g g0 gt
    simp [vanishing, hfalse]
  | cons entry tail ih =>
    rcases entry with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, _, hop, hout, r, rfl, ch⟩
    obtain ⟨j, hj, hrun⟩ := ih ch
    by_cases cheap : Free m (insert a (insert b r)) z
    · have loss := filter_card_free (fun w => vanished m w = true) a b z r hout
        (clip_both_vanish m a b z hop)
      change vanishing m (insert a (insert b r)) ≤ vanishing m (insert z r) + 1 at loss
      exact ⟨j, by simp only [List.length_cons]; omega,
        build_mono (project_free m a b z r cheap) hrun⟩
    · obtain ⟨hva, hvb, hma, hmb, hab, hnew⟩ := paid_step m a b z r hop cheap
      have paid : vanishing m (insert a (insert b r)) ≤ vanishing m (insert z r) := by
        simp only [vanishing, Finset.filter_insert, hva, hvb, Bool.false_eq_true, ite_false]
        split_ifs
        · exact Finset.card_le_card (Finset.subset_insert _ _)
        · exact le_rfl
      refine ⟨j+1, by simp only [List.length_cons]; omega, Or.inr
        ⟨clip m a, project_member m ha hma, clip m b, project_member m hb hmb,
          hab, clip m z, hnew, build_mono (project_next m a b z r) hrun⟩⟩

def forwardDiff (i : Fin 104) (w : W) : Prop :=
  w.getLsbD (104 + i.val) = true ∧ w.getLsbD i.val = false

def backwardDiff (i : Fin 104) (w : W) : Prop :=
  w.getLsbD (104 + i.val) = false ∧ w.getLsbD i.val = true

def ready (m : W) (i : Fin 104) : Prop :=
  m.getLsbD (104 + i.val) = true ∧ m.getLsbD i.val = true

theorem forward_spec (i : Fin 104) (w : W) :
    (forward w).getLsbD i.val = true ↔ forwardDiff i w := by
  have hi : i.val < 208 := by omega
  simp [forward, forwardDiff, hi, i.isLt, Nat.add_comm]

theorem backward_spec (i : Fin 104) (w : W) :
    (backward w).getLsbD i.val = true ↔ backwardDiff i w := by
  have hi : i.val < 208 := by omega
  have high : i.val + 104 < 208 := by omega
  simp [backward, backwardDiff, hi, high, i.isLt, Nat.add_comm]

theorem required_spec (i : Fin 104) (m : W) :
    (required m).getLsbD i.val = true ↔ ready m i := by
  simp [required, ready, i.isLt, Nat.add_comm]

private theorem foldCover (sep : W → Half) (ws : List W) (base : Half) (i : Nat) :
    (ws.foldl (fun c w => c ||| sep w) base).getLsbD i = true ↔
      base.getLsbD i = true ∨ ∃ w ∈ ws, (sep w).getLsbD i = true := by
  induction ws generalizing base with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, BitVec.getLsbD_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hb | hw) | hex)
      · exact Or.inl hb
      · exact Or.inr ⟨w, Or.inl rfl, hw⟩
      · obtain ⟨v, hv, he⟩ := hex
        exact Or.inr ⟨v, Or.inr hv, he⟩
    · rintro (hb | ⟨v, rfl | hv, he⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr he)
      · exact Or.inr ⟨v, hv, he⟩

theorem cover_spec (sep : W → Half) (ws : List W) (i : Nat) :
    (cover sep ws).getLsbD i = true ↔ ∃ w ∈ ws, (sep w).getLsbD i = true := by
  simp [cover, foldCover]

theorem exactGoal_diff (i : Fin 104) : forwardDiff i exactGoal := by
  have h : ∀ j : Fin 104, exactGoal.getLsbD (104 + j.val) = true ∧
      exactGoal.getLsbD j.val = false := by decide +kernel
  exact h i

theorem clip_goal_diff (m : W) (i : Fin 104) (h : ready m i) :
    forwardDiff i (clip m exactGoal) := by
  obtain ⟨ph, pl⟩ := exactGoal_diff i
  obtain ⟨mh, ml⟩ := h
  simp only [forwardDiff, clip, BitVec.getLsbD_and, mh, ml, ph, pl, Bool.and_self,
    Bool.and_false, and_self]

def signalSep (rev x y : Bool) : Prop :=
  (x = true ∧ y = false) ∨ (rev = true ∧ x = false ∧ y = true)

def separates (rev : Bool) (i : Fin 104) (w : W) : Prop :=
  (rev = false ∧ w = 0) ∨ signalSep rev (w.getLsbD (104 + i.val)) (w.getLsbD i.val)

private theorem and_sep : ∀ rev p n p' n' : Bool,
    signalSep rev (p && p') (n && n') → signalSep rev p n ∨ signalSep rev p' n' := by
  intro r p n q s
  cases r <;> cases p <;> cases n <;> cases q <;> cases s <;>
    simp [signalSep]

private theorem or_sep : ∀ rev p n p' n' : Bool,
    signalSep rev (p || p') (n || n') → signalSep rev p n ∨ signalSep rev p' n' := by
  intro r p n q s
  cases r <;> cases p <;> cases n <;> cases q <;> cases s <;>
    simp [signalSep]

private theorem flip_sep : ∀ p n : Bool, signalSep true (!p) (!n) → signalSep true p n := by
  unfold signalSep
  decide

theorem sep_preserved (m : W) (i : Fin 104) (h : ready m i) (rev : Bool)
    (a b z : W) (hz : z ∈ ops m a b) (sep : separates rev i z) :
    separates rev i a ∨ separates rev i b := by
  obtain ⟨sh, nz, _⟩ := mem_ops_iff.mp hz
  have delta := sep.resolve_left (fun hs => nz hs.2)
  have unary (w : W) (hd : signalSep rev
      ((m &&& ~~~w).getLsbD (104 + i.val)) ((m &&& ~~~w).getLsbD i.val)) :
      separates rev i 0 ∨ separates rev i w := by
    cases rev
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨hh, hl⟩ := h
      have low : decide (i.val < 208) = true := decide_eq_true (by omega)
      have high : decide (104 + i.val < 208) = true := decide_eq_true (by omega)
      have hd' : signalSep true (!(w.getLsbD (104 + i.val))) (!(w.getLsbD i.val)) := by
        simpa only [BitVec.getLsbD_and, BitVec.getLsbD_not, hh, hl, high, low, Bool.true_and] using hd
      exact Or.inr (Or.inr (flip_sep _ _ hd'))
  rcases sh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl | rfl⟩
  · exact unary b delta
  · exact (unary a delta).symm
  · rw [BitVec.getLsbD_and, BitVec.getLsbD_and] at delta
    exact (and_sep _ _ _ _ _ delta).imp Or.inr Or.inr
  · rw [BitVec.getLsbD_or, BitVec.getLsbD_or] at delta
    exact (or_sep _ _ _ _ _ delta).imp Or.inr Or.inr

theorem chain_cuts {m : W} {ws : List W} {gs : List (W × W × W)}
    (h : liveChain (ops m) (clip m exactGoal) gs ws.toFinset) : hasCuts m ws = true := by
  have witness (rev : Bool) (i : Fin 104) (hi : (required m).getLsbD i.val = true) :=
    chain_separates (separates rev i) (Or.inr (Or.inl (clip_goal_diff m i ((required_spec i m).mp hi))))
      (sep_preserved m i ((required_spec i m).mp hi) rev) h
  unfold hasCuts
  split_ifs with hzero
  · apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro j hj
    change ((cover forward ws ||| cover backward ws) &&& required m).getLsbD j =
      (required m).getLsbD j
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases req : (required m).getLsbD j
    · exact Bool.and_false _
    obtain ⟨w, hw, hd⟩ := witness true ⟨j, hj⟩ req
    rcases hd with ⟨bad, _⟩ | hd | ⟨_, hd⟩
    · contradiction
    · have e := (cover_spec forward ws j).mpr ⟨w, List.mem_toFinset.mp hw, (forward_spec ⟨j, hj⟩ w).mpr hd⟩
      rw [e]
      simp
    · have e := (cover_spec backward ws j).mpr ⟨w, List.mem_toFinset.mp hw, (backward_spec ⟨j, hj⟩ w).mpr hd⟩
      rw [e, Bool.or_true]
      simp
  · apply beq_iff_eq.mpr
    apply BitVec.eq_of_getElem_eq
    intro j hj
    change (cover forward ws &&& required m).getLsbD j = (required m).getLsbD j
    rw [BitVec.getLsbD_and]
    cases req : (required m).getLsbD j
    · exact Bool.and_false _
    obtain ⟨w, hw, hd⟩ := witness false ⟨j, hj⟩ req
    rcases hd with ⟨_, rfl⟩ | hd | ⟨bad, _⟩
    · exact (hzero (List.contains_iff_mem.mpr (List.mem_toFinset.mp hw))).elim
    · have e := (cover_spec forward ws j).mpr ⟨w, List.mem_toFinset.mp hw, (forward_spec ⟨j, hj⟩ w).mpr hd⟩
      rw [e]
      simp
    · contradiction

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def Admission (m g : W) (length : Nat) (s : Finset W) (grants : Limits) : Prop :=
  ∀ p ∈ grants, m = top ∧ clip p.1 g ≠ 0 ∧ clip p.1 g ≠ p.1 ∧
    ∀ j, build (ops p.1) (clip p.1 g) j (project p.1 s) → length ≤ j + p.2

theorem charged {m g a b z : W} {gs : List (W × W × W)} {r : Finset W} {ws next : List W}
    (hstep : z ∈ ops m a b)
    (hws : ws.toFinset = insert a (insert b r))
    (hn : next.Nodup) (hnext : next.toFinset = insert z r)
    (ht : liveChain (ops m) g gs (insert z r)) {grants : Limits}
    (ha : Admission m g (gs.length + 1) (insert a (insert b r)) grants) :
    ∃ remaining, charge ws z next grants = some remaining ∧
      Admission m g gs.length (insert z r) remaining := by
  induction grants with
  | nil => exact ⟨[], rfl, by simp [Admission]⟩
  | cons p ps ih =>
    obtain ⟨mask, allow⟩ := p
    obtain ⟨hmt, g0, gt, prior⟩ := ha (mask, allow) (List.mem_cons_self)
    obtain ⟨rem, hrem, rem_ok⟩ :=
      ih (fun p hp => ha p (List.mem_cons_of_mem _ hp))
    have cap := projection g0 gt (show liveChain (ops top) g gs (insert z r) by simpa only [hmt] using ht)
    obtain ⟨j, jcap, jsat⟩ := cap
    change j + vanishing mask (insert z r) ≤ gs.length at jcap
    have eq := zeroing_eq mask next hn
    rw [hnext] at eq
    have free_test : freeAt mask ws z = true ↔ Free mask (insert a (insert b r)) z := by
      rw [freeAt_iff, hws]
    by_cases hf : Free mask (insert a (insert b r)) z
    · have valid (n : Nat) (bld : build (ops mask) (clip mask g) n (project mask (insert z r))) :
          gs.length + 1 ≤ n + allow :=
        prior n (build_mono (project_free mask a b z r hf) bld)
      have cost := valid j jsat
      have ok : 1 + zeroing mask next ≤ allow := by omega
      refine ⟨(mask, allow - 1) :: rem, ?_, ?_⟩
      · simp only [charge, free_test.mpr hf, ite_true, if_pos ok, hrem, Option.map_some]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨hmt, g0, gt, ?_⟩
          intro n h
          have := valid n h
          omega
        · exact rem_ok p hp
    · have hop : z ∈ ops top a b := by simpa only [hmt] using hstep
      obtain ⟨_, _, hma, hmb, hab, hnew⟩ := paid_step mask a b z r hop hf
      have valid (n : Nat) (bld : build (ops mask) (clip mask g) n (project mask (insert z r))) :
          gs.length + 1 ≤ n + 1 + allow := by
        apply prior (n + 1)
        exact Or.inr ⟨clip mask a, project_member mask (by simp) hma,
          clip mask b, project_member mask (by simp) hmb, hab, clip mask z, hnew,
          build_mono (project_next mask a b z r) bld⟩
      have cost := valid j jsat
      have ok : 0 + zeroing mask next ≤ allow := by omega
      have freeFalse : freeAt mask ws z = false :=
        Bool.eq_false_iff.mpr (fun hh => hf (free_test.mp hh))
      refine ⟨(mask, allow) :: rem, ?_, ?_⟩
      · simp only [charge, freeFalse, Bool.false_eq_true, ite_false, if_pos ok, Nat.sub_zero, hrem, Option.map_some]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨hmt, g0, gt, ?_⟩
          intro n h
          have := valid n h
          omega
        · exact rem_ok p hp

theorem branch_mem {m a b z : W} {fuel : Nat} {grants rem : Limits} {ws r tail : List W}
    (pair : (a, b, r) ∈ pairs ws) (hop : z ∈ ops m a b)
    (new : z ∉ ws) (keep : tail ∈ keepChoices a b r)
    (size : (z :: tail).length ≤ fuel + 1)
    (cuts : hasCuts m (z :: tail) = true)
    (budget : charge ws z (z :: tail) grants = some rem) :
    (rem, z :: tail) ∈ branches m fuel grants ws := by
  unfold branches
  apply List.mem_flatMap.mpr
  refine ⟨(a,b,r), pair, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨z, List.mem_toFinset.mp hop, ?_⟩
  have fresh : ws.contains z = false :=
    Bool.eq_false_iff.mpr (fun h => new (List.contains_iff_mem.mp h))
  simp only [fresh, Bool.false_eq_true, ite_false]
  apply List.mem_filterMap.mpr
  refine ⟨tail, keep, ?_⟩
  have small : tail.length ≤ fuel := by simpa using size
  simp [small, cuts, budget]

theorem replay_complete {m : W} {gs : List (W × W × W)} {ws : List W}
    {grants : Limits} {fuel : Nat}
    (hnd : ws.Nodup) (length : gs.length ≤ fuel)
    (h : liveChain (ops m) (clip m exactGoal) gs ws.toFinset)
    (budget : Admission m (clip m exactGoal) gs.length ws.toFinset grants) :
    replay m (clip m exactGoal) fuel grants ws = true := by
  induction gs generalizing ws grants fuel with
  | nil =>
    have eq := singleton_list hnd h
    subst ws
    cases fuel <;> simp [replay]
  | cons event gs ih =>
    obtain ⟨a,b,z⟩ := event
    cases fuel with
    | zero => simp at length
    | succ k =>
      have len : gs.length ≤ k := by simpa using length
      obtain ⟨ha, hb, hab, hop, hfresh, r, hws, ht⟩ := h
      obtain ⟨rs, hbpair, hperm⟩ :=
        pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have helper (a' b' : W) (perm : ws.Perm (a' :: b' :: rs))
          (pair : (a', b', rs) ∈ pairs ws) (ope : z ∈ ops m a' b')
          (eq : ws.toFinset = insert a' (insert b' r)) :
          (branches m k grants ws).any (fun c => replay m (clip m exactGoal) k c.1 c.2) = true := by
        obtain ⟨kept, hkept, hkeep, he⟩ := recover_kept perm hnd eq
        have e : (z :: kept).toFinset = insert z r := by
          simp only [List.toFinset_cons, he]
        have hz : z ∉ ws := fun hz => hfresh (List.mem_toFinset.mpr hz)
        have hnext : (z :: kept).Nodup := by
          apply List.nodup_cons.mpr
          refine ⟨?_, hkeep⟩
          intro hz
          apply hfresh
          have mem : z ∈ kept.toFinset := List.mem_toFinset.mpr hz
          rw [he] at mem
          rw [hws]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)
        have ch : liveChain (ops m) (clip m exactGoal) gs (z :: kept).toFinset := e.symm ▸ ht
        have card := chain_card ch
        have small : (z :: kept).length ≤ k + 1 := by
          rw [List.toFinset_card_of_nodup hnext] at card
          omega
        have side : Admission m (clip m exactGoal) (gs.length + 1)
            (insert a' (insert b' r)) grants := by
          rw [← eq]
          exact budget
        obtain ⟨rem, hm, adm⟩ := charged ope eq hnext e ht side
        have good := ih hnext len ch (e.symm ▸ adm)
        exact List.any_eq_true.mpr
          ⟨(rem, z :: kept), branch_mem pair ope hz hkept small (chain_cuts ch) hm, good⟩
      rw [replay, Bool.or_eq_true]
      right
      rcases hbpair with direct | swapped
      · exact helper a b hperm direct hop hws
      · exact helper b a (hperm.trans (.swap _ _ _)) swapped
          (choices_comm m a b ▸ hop) (by simpa only [Finset.insert_comm] using hws)

def rootCheck (mask goal : W) (fuel : Nat) (limits : Limits) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ fuel + 1) && hasCuts mask ws && replay mask goal fuel limits ws

theorem root_complete {m : W} {gs : List (W × W × W)} {s : Finset W}
    {k : Nat} {ls : Limits} {inputs : List W}
    (nd : inputs.Nodup) (sub : s ⊆ inputs.toFinset)
    (hs : gs.length ≤ k) (h : liveChain (ops m) (clip m exactGoal) gs s)
    (adm : Admission m (clip m exactGoal) gs.length s ls) :
    rootCheck m (clip m exactGoal) k ls inputs = true := by
  let ws := inputs.filter (fun w => decide (w ∈ s))
  have eq : ws.toFinset = s := by
    ext v
    simp [ws, and_iff_right_of_imp (fun h => List.mem_toFinset.mp (sub h))]
  have nodup : ws.Nodup := nd.filter _
  have ch : liveChain (ops m) (clip m exactGoal) gs ws.toFinset := eq.symm ▸ h
  have hcard := chain_card ch
  rw [List.toFinset_card_of_nodup nodup] at hcard
  have size : ws.length ≤ k + 1 := by omega
  have ok := replay_complete nodup hs ch (eq.symm ▸ adm)
  apply List.any_eq_true.mpr
  exact ⟨ws, List.mem_sublists.mpr List.filter_sublist, by simp [size, chain_cuts ch, ok]⟩

theorem build_raise {α : Type} [DecidableEq α] {op : α → α → Finset α}
    {g : α} {s : Finset α} {j k : Nat}
    (h : build op g j s) (le : j ≤ k) : build op g k s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction n with
  | zero => exact h
  | succ n ih => exact Or.inl ih

theorem minor_of_root_false {mask : W} {inputs : List W}
    (nd : inputs.Nodup)
    (checked : rootCheck mask (clip mask exactGoal) 7 [] inputs = false) :
    ¬ build (ops mask) (clip mask exactGoal) 7 inputs.toFinset := by
  intro h
  obtain ⟨gs, length, s, sub, chain⟩ := compress_chain h
  have ok := root_complete (ls := []) nd sub length chain (by intro p hp; simp at hp)
  rw [checked] at ok
  contradiction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem clip_top_goal : clip top exactGoal = exactGoal := BitVec.allOnes_and

theorem get_build (C : Circuit) (hc : FanInTwo C)
    (rep : ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = target i j) :
    build (ops top) exactGoal C.gates.length inputFrontier.toFinset := by
  have hr (k : Fin 208) : (C.gates.foldl step (raw.map (bit k))).getD C.output false =
      bit k exactGoal := by
    rw [input_rows k, target_rows k]
    exact rep (sample k).1 (sample k).2
  have knownRaw : ∀ w ∈ raw, known inputFrontier.toFinset w := by
    intro w h _ _
    exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ h)
  have h0 : (0 : W) ∈ inputFrontier.toFinset :=
    List.mem_toFinset.mpr List.mem_cons_self
  exact compile exactGoal (by decide) (by decide) C.gates C.output hc raw _
    knownRaw h0 hr

theorem impossible {m : W} {s : Finset W} {n : Nat}
    (hsmall : n ≤ 9) (sub : s ⊆ inputFrontier.toFinset)
    (all : project m inputFrontier.toFinset = (minorFrontier m).toFinset)
    (lower : ¬ build (ops m) (clip m exactGoal) 7 (minorFrontier m).toFinset) :
    ∀ j, build (ops m) (clip m exactGoal) j (project m s) → n ≤ j + 1 := by
  intro j h
  have hs := project_mono m sub
  rw [all] at hs
  by_contra large
  have jsmall : j ≤ 7 := by omega
  exact lower (build_raise (build_mono hs h) jsmall)

theorem full_admission {s : Finset W} {n : Nat} (n9 : n ≤ 9)
    (sub : s ⊆ inputFrontier.toFinset)
    (floor3 : ¬ build (ops m3) (clip m3 exactGoal) 7 (minorFrontier m3).toFinset)
    (floor4 : ¬ build (ops m4) (clip m4 exactGoal) 7 (minorFrontier m4).toFinset)
    (floor5 : ¬ build (ops m5) (clip m5 exactGoal) 7 (minorFrontier m5).toFinset) :
    Admission top (clip top exactGoal) n s fullGrants := by
  rw [clip_top_goal]
  intro p hp
  simp only [fullGrants, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨rfl, by decide, by decide, impossible n9 sub (by decide +kernel) floor3⟩
  · exact ⟨rfl, by decide, by decide, impossible n9 sub (by decide +kernel) floor4⟩
  · exact ⟨rfl, by decide, by decide, impossible n9 sub (by decide +kernel) floor5⟩

set_option maxHeartbeats 2000000 in
theorem lower
    (check3 : rootCheck m3 (clip m3 exactGoal) 7 [] (minorFrontier m3) = false)
    (check4 : rootCheck m4 (clip m4 exactGoal) 7 [] (minorFrontier m4) = false)
    (check5 : rootCheck m5 (clip m5 exactGoal) 7 [] (minorFrontier m5) = false)
    (checkFull : rootCheck top (clip top exactGoal) 9 fullGrants inputFrontier = false)
    (C : Circuit) (hc : FanInTwo C) (small : C.size ≤ 9)
    (rep : ∀ i j : Fin 6,
      C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = target i j) : False := by
  have h := get_build C hc rep
  rw [← clip_top_goal] at h
  obtain ⟨gs, len, s, sub, chain⟩ := compress_chain h
  have len9 : gs.length ≤ 9 := Nat.le_trans len small
  have adm := full_admission len9 sub
    (minor_of_root_false (mask := m3) (inputs := minorFrontier m3) (by decide +kernel) check3)
    (minor_of_root_false (mask := m4) (inputs := minorFrontier m4) (by decide +kernel) check4)
    (minor_of_root_false (mask := m5) (inputs := minorFrontier m5) (by decide +kernel) check5)
  have found := root_complete (m := top) (k := 9) (ls := fullGrants) (inputs := inputFrontier)
    (by decide +kernel : inputFrontier.Nodup) sub len9 chain adm
  exact Bool.false_ne_true (checkFull.symm.trans found)

def descend (m goal : W) (k : Nat) (child : Limits → List W → Bool)
    (grants : Limits) (ws : List W) : Bool :=
  ws == [goal] || (branches m k grants ws).any (fun c => child c.1 c.2)

theorem descend_eq (m goal : W) (k : Nat) (child : Limits → List W → Bool)
    (h : child = replay m goal k) : descend m goal k child = replay m goal (k + 1) := by
  subst child
  funext grants ws
  rfl

def checkedFront (f : Limits → List W → Bool) (c : Frontier) : Bool := !(f c.1 c.2)

def skipKnown (done : List Frontier) (f : Limits → List W → Bool) (ls : Limits) (ws : List W) : Bool :=
  if done.contains (ls, ws) then false else f ls ws

theorem skipKnown_eq (done : List Frontier) (f : Limits → List W → Bool)
    (h : done.all (checkedFront f) = true) : skipKnown done f = f := by
  funext ls ws
  unfold skipKnown
  split_ifs with found
  · have proof := List.all_eq_true.mp h _ (List.contains_iff_mem.mp found)
    change !(f ls ws) = true at proof
    cases v : f ls ws <;> simp_all
  · rfl

def rootWith (mask : W) (fuel : Nat) (limits : Limits) (inputs : List W)
    (run : Limits → List W → Bool) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ fuel + 1) && hasCuts mask ws && run limits ws

theorem rootWith_eq (mask goal : W) (fuel : Nat) (limits : Limits) (inputs : List W)
    (run : Limits → List W → Bool) (h : run = replay mask goal fuel) :
    rootWith mask fuel limits inputs run = rootCheck mask goal fuel limits inputs := by
  subst run
  rfl

abbrev sig0 : W := (word 0 0 549822930945 549822930945)
abbrev sig1 : W := (word 0 0 1099645861890 1099645861890)
abbrev sig2 : W := (word 0 0 4398583447560 4398583447560)
abbrev sig3 : W := (word 0 0 4948406378505 4948406378505)
abbrev sig4 : W := (word 0 0 8797166895120 8797166895120)
abbrev sig5 : W := (word 0 0 17594333790240 17594333790240)
abbrev sig6 : W := (word 0 0 35188667580480 35188667580480)
abbrev sig7 : W := (word 0 0 140754670321920 140754670321920)
abbrev sig8 : W := (word 0 0 281509340643840 281509340643840)
abbrev sig9 : W := (word 0 0 1126037362575360 1126037362575360)
abbrev sig10 : W := (word 0 67100672 0 0)
abbrev sig11 : W := (word 0 67100672 8797166895120 8797166895120)
abbrev sig12 : W := (word 0 67100672 35188667580480 35188667580480)
abbrev sig13 : W := (word 0 549688705024 0 0)
abbrev sig14 : W := (word 0 549755813887 1649468792835 1649468792835)
abbrev sig15 : W := (word 0 4503049871556608 0 0)
abbrev sig16 : W := (word 0 4503049871556608 549822930945 549822930945)
abbrev sig17 : W := (word 0 4503049871556608 2573171316822600 2573171316822600)
abbrev sig18 : W := (word 0 4503049871556608 3417699338754120 3417699338754120)
abbrev sig19 : W := (word 0 4503049871556608 3699208679397960 3699208679397960)
abbrev sig20 : W := (word 0 4503049871556608 3699758502328905 3699758502328905)
abbrev sig21 : W := (word 0 4503049938665471 1649468792835 1649468792835)
abbrev sig22 : W := (word 0 4503049938665471 3419348807546955 3419348807546955)
abbrev sig23 : W := (word 0 4503599560269823 1649468792835 1649468792835)
abbrev sig24 : W := (word 0 4503599627370495 549822930945 549822930945)
abbrev sig25 : W := (word 0 4503599627370495 1099645861890 1099645861890)
abbrev sig26 : W := (word 0 4503599627370495 1649468792835 1649468792835)
abbrev sig27 : W := (word 0 4503599627370495 2573721139753545 2573721139753545)
abbrev sig28 : W := (word 0 4503599627370495 3700858148190795 3700858148190795)
abbrev sig29 : W := (word 8191 0 0 0)
abbrev sig30 : W := (word 8191 0 549822930945 549822930945)
abbrev sig31 : W := (word 8191 0 35188667580480 35188667580480)
abbrev sig32 : W := (word 8191 67100672 0 0)
abbrev sig33 : W := (word 8191 4503049871556608 3699208679397960 3699208679397960)
abbrev sig34 : W := (word 8191 4503599627370495 1649468792835 1649468792835)
abbrev sig35 : W := (word 67100672 0 0 0)
abbrev sig36 : W := (word 67100672 0 549822930945 549822930945)
abbrev sig37 : W := (word 67100672 549688705024 219929172378000 219929172378000)
abbrev sig38 : W := (word 67100672 549688705024 360683842699920 360683842699920)
abbrev sig39 : W := (word 67100672 549688705024 501438513021840 501438513021840)
abbrev sig40 : W := (word 67100672 549688705024 501988335952785 501988335952785)
abbrev sig41 : W := (word 67100672 549755813887 221578641170835 221578641170835)
abbrev sig42 : W := (word 67100672 4503599560261632 2652345818878680 2652345818878680)
abbrev sig43 : W := (word 67100672 4503599560269823 2611109099057805 2611109099057805)
abbrev sig44 : W := (word 67100672 4503599627370495 361233665630865 361233665630865)
abbrev sig45 : W := (word 67100672 4503599627370495 503087981814675 503087981814675)
abbrev sig46 : W := (word 67100672 4503599627370495 3920787320568795 3920787320568795)
abbrev sig47 : W := (word 67108863 0 7147698102285 7147698102285)
abbrev sig48 : W := (word 67108863 549688705024 367831540802205 367831540802205)
abbrev sig49 : W := (word 67108863 549688705024 501438513021840 501438513021840)
abbrev sig50 : W := (word 67108863 4503049871556608 2575920431477325 2575920431477325)
abbrev sig51 : W := (word 67108863 4503599627370495 7147698102285 7147698102285)
abbrev sig52 : W := (word 549688705024 0 0 0)
abbrev sig53 : W := (word 549688705024 0 722467331261730 722467331261730)
abbrev sig54 : W := (word 549688705024 0 1707750023515170 1707750023515170)
abbrev sig55 : W := (word 549688705024 0 1848504693837090 1848504693837090)
abbrev sig56 : W := (word 549688705024 0 1849054516768035 1849054516768035)
abbrev sig57 : W := (word 549688705024 549688705024 722467331261730 722467331261730)
abbrev sig58 : W := (word 549688705024 549755813887 723017154192675 723017154192675)
abbrev sig59 : W := (word 549688705024 4503049871556608 3999411999693930 3999411999693930)
abbrev sig60 : W := (word 549688705024 4503049871564799 3949378112977935 3949378112977935)
abbrev sig61 : W := (word 549688705024 4503049938665471 1708299846446115 1708299846446115)
abbrev sig62 : W := (word 549688713215 0 7147698102285 7147698102285)
abbrev sig63 : W := (word 549688713215 0 1714897721617455 1714897721617455)
abbrev sig64 : W := (word 549688713215 0 1848504693837090 1848504693837090)
abbrev sig65 : W := (word 549688713215 4503049871556608 3420448453408845 3420448453408845)
abbrev sig66 : W := (word 549688713215 4503049938665471 8247343964175 8247343964175)
abbrev sig67 : W := (word 549755805696 0 7147698102285 7147698102285)
abbrev sig68 : W := (word 549755805696 0 4440369990311820 4440369990311820)
abbrev sig69 : W := (word 549755805696 549688705024 801641833317810 801641833317810)
abbrev sig70 : W := (word 549755805696 549688713215 777999447287175 777999447287175)
abbrev sig71 : W := (word 549755805696 4503599560269823 4442019459104655 4442019459104655)
abbrev sig72 : W := (word 549755805696 4503599560269823 4477208126685135 4477208126685135)
abbrev sig73 : W := (word 549755805696 4503599627370495 4442019459104655 4442019459104655)
abbrev sig74 : W := (word 549755813887 0 2749114654725 2749114654725)
abbrev sig75 : W := (word 549755813887 0 6597875171340 6597875171340)
abbrev sig76 : W := (word 549755813887 0 7147698102285 7147698102285)
abbrev sig77 : W := (word 549755813887 0 725216445916455 725216445916455)
abbrev sig78 : W := (word 549755813887 549688705024 2749114654725 2749114654725)
abbrev sig79 : W := (word 549755813887 549688705024 222678287032725 222678287032725)
abbrev sig80 : W := (word 549755813887 549755813887 3848760516615 3848760516615)
abbrev sig81 : W := (word 549755813887 4503049871556608 3701957794052685 3701957794052685)
abbrev sig82 : W := (word 549755813887 4503599560269823 4442019459104655 4442019459104655)
abbrev sig83 : W := (word 549755813887 4503599627370495 8247343964175 8247343964175)
abbrev sig84 : W := (word 549755813887 4503599627370495 509685856986015 509685856986015)
abbrev sig85 : W := (word 549755813887 4503599627370495 3703057439914575 3703057439914575)
abbrev sig86 : W := (word 4503049871556608 0 4495352283406320 4495352283406320)
abbrev sig87 : W := (word 4503049871556608 67100672 61580168265840 61580168265840)
abbrev sig88 : W := (word 4503049871556608 549755813887 801641833317810 801641833317810)
abbrev sig89 : W := (word 4503049871556608 4503049938665471 3995013416246370 3995013416246370)
abbrev sig90 : W := (word 4503049871556608 4503599627370495 2647947235431120 2647947235431120)
abbrev sig91 : W := (word 4503049871556608 4503599627370495 4496451929268210 4496451929268210)
abbrev sig92 : W := (word 4503049871556608 4503599627370495 4497001752199155 4497001752199155)
abbrev sig93 : W := (word 4503049871564799 0 61580168265840 61580168265840)
abbrev sig94 : W := (word 4503049871564799 67100672 26391500685360 26391500685360)
abbrev sig95 : W := (word 4503049871564799 67100672 43985834475600 43985834475600)
abbrev sig96 : W := (word 4503049871564799 67100672 52783001370720 52783001370720)
abbrev sig97 : W := (word 4503049871564799 67100672 61580168265840 61580168265840)
abbrev sig98 : W := (word 4503049871564799 67100672 62129991196785 62129991196785)
abbrev sig99 : W := (word 4503049871564799 549755805696 26391500685360 26391500685360)
abbrev sig100 : W := (word 4503049871564799 549755813887 28040969478195 28040969478195)
abbrev sig101 : W := (word 4503049871564799 4503049938657280 2581968483717720 2581968483717720)
abbrev sig102 : W := (word 4503049871564799 4503049938657280 3435293672544360 3435293672544360)
abbrev sig103 : W := (word 4503049871564799 4503049938665471 54432470163555 54432470163555)
abbrev sig104 : W := (word 4503049871564799 4503049938665471 2294411090833485 2294411090833485)
abbrev sig105 : W := (word 4503049871564799 4503599627370495 44535657406545 44535657406545)
abbrev sig106 : W := (word 4503049871564799 4503599627370495 63229637058675 63229637058675)
abbrev sig107 : W := (word 4503049871564799 4503599627370495 3727249648876155 3727249648876155)
abbrev sig108 : W := (word 4503049871564799 4503599627370495 4496451929268210 4496451929268210)
abbrev sig109 : W := (word 4503049938665471 0 2654545110602460 2654545110602460)
abbrev sig110 : W := (word 4503049938665471 67100672 51133532577885 51133532577885)
abbrev sig111 : W := (word 4503049938665471 549755805696 237523506168240 237523506168240)
abbrev sig112 : W := (word 4503049938665471 549755805696 395872510280400 395872510280400)
abbrev sig113 : W := (word 4503049938665471 549755813887 81923616710805 81923616710805)
abbrev sig114 : W := (word 4503049938665471 4503599627370495 555870983185395 555870983185395)
abbrev sig115 : W := (word 4503599560269823 0 4000511645555820 4000511645555820)
abbrev sig116 : W := (word 4503599560269823 67100672 59930699473005 59930699473005)
abbrev sig117 : W := (word 4503599560269823 67100672 731264498156850 731264498156850)
abbrev sig118 : W := (word 4503599560269823 67100672 1742938691095650 1742938691095650)
abbrev sig119 : W := (word 4503599560269823 67108863 584461775594535 584461775594535)
abbrev sig120 : W := (word 4503599627362304 4503599627370495 4503599627370495 4503599627370495)
abbrev sig121 : W := (word 4503599627370495 0 802741479179700 802741479179700)
abbrev sig122 : W := (word 4503599627370495 0 4501950158577660 4501950158577660)
abbrev sig123 : W := (word 4503599627370495 0 4502499981508605 4502499981508605)
abbrev sig124 : W := (word 4503599627370495 67100672 29140615340085 29140615340085)
abbrev sig125 : W := (word 4503599627370495 67100672 68727866368125 68727866368125)
abbrev sig126 : W := (word 4503599627370495 67100672 4501950158577660 4501950158577660)
abbrev sig127 : W := (word 4503599627370495 67108863 804390947972535 804390947972535)
abbrev sig128 : W := (word 4503599627370495 4503049938657280 3728349294738045 3728349294738045)
abbrev sig129 : W := (word 4503599627370495 4503599627370495 69827512230015 69827512230015)
abbrev sig130 : W := (word 4503599627370495 4503599627370495 4503049804439550 4503049804439550)

def run_m3_6 := replay m3 (clip m3 exactGoal) 6
theorem run_m3_6_eq : run_m3_6 = replay m3 (clip m3 exactGoal) 6 := rfl

def tab_m3_6_0 : List Frontier :=
  [([], [sig115, 0, sig62, sig96, sig54, sig18]),
   ([], [sig115, 0, sig21, sig62, sig96, sig54, sig18]),
   ([], [sig89, 0, sig21, sig96, sig54, sig18]),
   ([], [sig89, 0, sig62, sig21, sig96, sig54, sig18]),
   ([], [sig60, 0, sig21, sig62, sig54, sig18])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m3_6_0 : tab_m3_6_0.all (checkedFront run_m3_6) = true := by
  decide +kernel

def tab_m3_6_1 : List Frontier :=
  [([], [sig60, 0, sig96, sig21, sig62, sig54, sig18]),
   ([], [sig104, 0, sig21, sig62, sig96, sig18]),
   ([], [sig104, 0, sig54, sig21, sig62, sig96, sig18]),
   ([], [sig119, 0, sig21, sig62, sig96, sig54]),
   ([], [sig119, 0, sig18, sig21, sig62, sig96, sig54]),
   ([], [sig0, sig21, sig62, 0, sig96, sig54, sig18]),
   ([], [sig66, sig62, 0, sig96, sig54, sig18]),
   ([], [sig66, sig21, sig62, 0, sig96, sig54, sig18]),
   ([], [sig10, sig21, sig96, 0, sig62, sig54, sig18]),
   ([], [sig103, sig21, 0, sig62, sig54, sig18]),
   ([], [sig103, sig96, 0, sig62, sig54, sig18]),
   ([], [sig103, sig21, sig96, 0, sig62, sig54, sig18])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m3_6_1 : tab_m3_6_1.all (checkedFront run_m3_6) = true := by
  decide +kernel

def tab_m3_6_2 : List Frontier :=
  [([], [sig1, sig21, sig54, 0, sig62, sig96, sig18]),
   ([], [sig61, sig54, 0, sig62, sig96, sig18]),
   ([], [sig61, sig21, sig54, 0, sig62, sig96, sig18]),
   ([], [sig15, sig18, 0, sig62, sig96, sig54]),
   ([], [sig15, sig21, sig18, 0, sig62, sig96, sig54]),
   ([], [sig22, sig21, 0, sig62, sig96, sig54]),
   ([], [sig22, sig21, sig18, 0, sig62, sig96, sig54]),
   ([], [sig29, sig62, 0, sig21, sig54, sig18]),
   ([], [sig29, sig62, sig96, 0, sig21, sig54, sig18]),
   ([], [sig116, sig96, 0, sig21, sig54, sig18]),
   ([], [sig116, sig62, sig96, 0, sig21, sig54, sig18]),
   ([], [sig52, sig62, sig54, 0, sig21, sig96, sig18]),
   ([], [sig63, sig62, sig54, 0, sig21, sig96, sig18]),
   ([], [sig2, sig62, sig18, 0, sig21, sig96, sig54])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m3_6_2 : tab_m3_6_2.all (checkedFront run_m3_6) = true := by
  decide +kernel

def tab_m3_6_3 : List Frontier :=
  [([], [sig65, sig62, 0, sig21, sig96, sig54]),
   ([], [sig65, sig18, 0, sig21, sig96, sig54]),
   ([], [sig65, sig62, sig18, 0, sig21, sig96, sig54]),
   ([], [sig5, sig96, sig54, 0, sig21, sig62, sig18]),
   ([], [sig118, sig54, 0, sig21, sig62, sig18]),
   ([], [sig118, sig96, sig54, 0, sig21, sig62, sig18]),
   ([], [sig6, sig96, 0, sig21, sig62, sig54]),
   ([], [sig6, sig96, sig18, 0, sig21, sig62, sig54]),
   ([], [sig102, sig18, 0, sig21, sig62, sig54]),
   ([], [sig102, sig96, sig18, 0, sig21, sig62, sig54]),
   ([], [sig9, sig54, sig18, 0, sig21, sig62, sig96])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m3_6_3 : tab_m3_6_3.all (checkedFront run_m3_6) = true := by
  decide +kernel

def tab_m3_6_4 : List Frontier :=
  [([], [sig59, sig54, 0, sig21, sig62, sig96]),
   ([], [sig59, sig18, 0, sig21, sig62, sig96]),
   ([], [sig59, sig54, sig18, 0, sig21, sig62, sig96])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m3_6_4 : tab_m3_6_4.all (checkedFront run_m3_6) = true := by
  decide +kernel

def table_m3_6 : List Frontier :=
  tab_m3_6_0 ++ tab_m3_6_1 ++ tab_m3_6_2 ++ tab_m3_6_3 ++ tab_m3_6_4

theorem all_m3_6 : table_m3_6.all (checkedFront run_m3_6) = true := by
  simp only [table_m3_6, List.all_append, checked_m3_6_0, checked_m3_6_1, checked_m3_6_2, checked_m3_6_3, checked_m3_6_4, Bool.and_self]

def cut_m3_6 := skipKnown table_m3_6 run_m3_6
theorem cut_m3_6_eq : cut_m3_6 = replay m3 (clip m3 exactGoal) 6 :=
  (skipKnown_eq table_m3_6 run_m3_6 all_m3_6).trans run_m3_6_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem verified_m3 : rootCheck m3 (clip m3 exactGoal) 7 [] (minorFrontier m3) = false := by
  rw [← rootWith_eq m3 (clip m3 exactGoal) 7 [] (minorFrontier m3)
    (descend m3 (clip m3 exactGoal) 6 cut_m3_6) (descend_eq m3 (clip m3 exactGoal) 6 cut_m3_6 cut_m3_6_eq)]
  decide +kernel

def run_m4_6 := replay m4 (clip m4 exactGoal) 6
theorem run_m4_6_eq : run_m4_6 = replay m4 (clip m4 exactGoal) 6 := rfl

def tab_m4_6_0 : List Frontier :=
  [([], [sig109, 0, sig47, sig95, sig38, sig17]),
   ([], [sig109, 0, sig24, sig47, sig95, sig38, sig17]),
   ([], [sig90, 0, sig24, sig95, sig38, sig17]),
   ([], [sig90, 0, sig47, sig24, sig95, sig38, sig17]),
   ([], [sig43, 0, sig24, sig47, sig38, sig17]),
   ([], [sig43, 0, sig95, sig24, sig47, sig38, sig17]),
   ([], [sig104, 0, sig24, sig47, sig95, sig17]),
   ([], [sig104, 0, sig38, sig24, sig47, sig95, sig17])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m4_6_0 : tab_m4_6_0.all (checkedFront run_m4_6) = true := by
  decide +kernel

def tab_m4_6_1 : List Frontier :=
  [([], [sig113, 0, sig24, sig47, sig95, sig38]),
   ([], [sig113, 0, sig17, sig24, sig47, sig95, sig38]),
   ([], [sig0, sig24, sig47, 0, sig95, sig38, sig17]),
   ([], [sig51, sig47, 0, sig95, sig38, sig17]),
   ([], [sig51, sig24, sig47, 0, sig95, sig38, sig17]),
   ([], [sig10, sig24, sig95, 0, sig47, sig38, sig17]),
   ([], [sig105, sig24, 0, sig47, sig38, sig17]),
   ([], [sig105, sig95, 0, sig47, sig38, sig17]),
   ([], [sig105, sig24, sig95, 0, sig47, sig38, sig17]),
   ([], [sig13, sig24, sig38, 0, sig47, sig95, sig17]),
   ([], [sig44, sig24, 0, sig47, sig95, sig17]),
   ([], [sig44, sig24, sig38, 0, sig47, sig95, sig17]),
   ([], [sig15, sig24, sig17, 0, sig47, sig95, sig38]),
   ([], [sig27, sig24, 0, sig47, sig95, sig38])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m4_6_1 : tab_m4_6_1.all (checkedFront run_m4_6) = true := by
  decide +kernel

def tab_m4_6_2 : List Frontier :=
  [([], [sig27, sig24, sig17, 0, sig47, sig95, sig38]),
   ([], [sig29, sig47, 0, sig24, sig38, sig17]),
   ([], [sig29, sig47, sig95, 0, sig24, sig38, sig17]),
   ([], [sig110, sig95, 0, sig24, sig38, sig17]),
   ([], [sig110, sig47, sig95, 0, sig24, sig38, sig17]),
   ([], [sig35, sig47, sig38, 0, sig24, sig95, sig17]),
   ([], [sig48, sig47, sig38, 0, sig24, sig95, sig17]),
   ([], [sig2, sig47, sig17, 0, sig24, sig95, sig38]),
   ([], [sig50, sig47, 0, sig24, sig95, sig38]),
   ([], [sig50, sig17, 0, sig24, sig95, sig38]),
   ([], [sig50, sig47, sig17, 0, sig24, sig95, sig38]),
   ([], [sig4, sig95, sig38, 0, sig24, sig47, sig17]),
   ([], [sig112, sig38, 0, sig24, sig47, sig17]),
   ([], [sig112, sig95, sig38, 0, sig24, sig47, sig17])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m4_6_2 : tab_m4_6_2.all (checkedFront run_m4_6) = true := by
  decide +kernel

def tab_m4_6_3 : List Frontier :=
  [([], [sig6, sig95, 0, sig24, sig47, sig38]),
   ([], [sig6, sig95, sig17, 0, sig24, sig47, sig38]),
   ([], [sig101, sig17, 0, sig24, sig47, sig38]),
   ([], [sig101, sig95, sig17, 0, sig24, sig47, sig38]),
   ([], [sig8, sig38, sig17, 0, sig24, sig47, sig95]),
   ([], [sig42, sig38, 0, sig24, sig47, sig95]),
   ([], [sig42, sig17, 0, sig24, sig47, sig95]),
   ([], [sig42, sig38, sig17, 0, sig24, sig47, sig95])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m4_6_3 : tab_m4_6_3.all (checkedFront run_m4_6) = true := by
  decide +kernel

def table_m4_6 : List Frontier :=
  tab_m4_6_0 ++ tab_m4_6_1 ++ tab_m4_6_2 ++ tab_m4_6_3

theorem all_m4_6 : table_m4_6.all (checkedFront run_m4_6) = true := by
  simp only [table_m4_6, List.all_append, checked_m4_6_0, checked_m4_6_1, checked_m4_6_2, checked_m4_6_3, Bool.and_self]

def cut_m4_6 := skipKnown table_m4_6 run_m4_6
theorem cut_m4_6_eq : cut_m4_6 = replay m4 (clip m4 exactGoal) 6 :=
  (skipKnown_eq table_m4_6 run_m4_6 all_m4_6).trans run_m4_6_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem verified_m4 : rootCheck m4 (clip m4 exactGoal) 7 [] (minorFrontier m4) = false := by
  rw [← rootWith_eq m4 (clip m4 exactGoal) 7 [] (minorFrontier m4)
    (descend m4 (clip m4 exactGoal) 6 cut_m4_6) (descend_eq m4 (clip m4 exactGoal) 6 cut_m4_6 cut_m4_6_eq)]
  decide +kernel

def run_m5_5 := replay m5 (clip m5 exactGoal) 5
theorem run_m5_5_eq : run_m5_5 = replay m5 (clip m5 exactGoal) 5 := rfl

def tab_m5_5_0 : List Frontier :=
  [([], [sig127, 0, sig37, sig74, sig94, sig53]),
   ([], [sig78, sig37, 0, sig94, sig53]),
   ([], [sig78, sig13, sig37, 0, sig94, sig53]),
   ([], [sig78, sig74, sig37, 0, sig94, sig53]),
   ([], [sig99, sig13, sig37, 0, sig74, sig53]),
   ([], [sig99, sig94, sig37, 0, sig74, sig53]),
   ([], [sig57, sig13, sig37, 0, sig74, sig94]),
   ([], [sig57, sig53, sig37, 0, sig74, sig94]),
   ([], [sig119, 0, sig13, sig74, sig94, sig53]),
   ([], [sig111, sig37, sig13, 0, sig74, sig53]),
   ([], [sig69, sig13, 0, sig74, sig94]),
   ([], [sig69, sig37, sig13, 0, sig74, sig94]),
   ([], [sig69, sig53, sig13, 0, sig74, sig94]),
   ([], [sig88, 0, sig13, sig37, sig94, sig53]),
   ([], [sig70, 0, sig13, sig37, sig74, sig53]),
   ([], [sig113, 0, sig13, sig37, sig74, sig94]),
   ([], [sig29, sig74, sig13, sig37, 0, sig53]),
   ([], [sig124, sig94, sig13, sig37, 0, sig53]),
   ([], [sig117, sig53, sig13, sig37, 0, sig74])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_5_0 : tab_m5_5_0.all (checkedFront run_m5_5) = true := by
  decide +kernel

def table_m5_5 : List Frontier :=
  tab_m5_5_0

theorem all_m5_5 : table_m5_5.all (checkedFront run_m5_5) = true := by
  simp only [table_m5_5, List.all_append, checked_m5_5_0, Bool.and_self]

def cut_m5_5 := skipKnown table_m5_5 run_m5_5
theorem cut_m5_5_eq : cut_m5_5 = replay m5 (clip m5 exactGoal) 5 :=
  (skipKnown_eq table_m5_5 run_m5_5 all_m5_5).trans run_m5_5_eq

def run_m5_6 := descend m5 (clip m5 exactGoal) 5 cut_m5_5
theorem run_m5_6_eq : run_m5_6 = replay m5 (clip m5 exactGoal) 6 :=
  descend_eq m5 (clip m5 exactGoal) 5 cut_m5_5 cut_m5_5_eq

def tab_m5_6_0 : List Frontier :=
  [([], [sig121, 0, sig74, sig94, sig37, sig53]),
   ([], [sig121, 0, sig14, sig74, sig94, sig37, sig53]),
   ([], [sig88, 0, sig14, sig94, sig37, sig53]),
   ([], [sig88, 0, sig74, sig14, sig94, sig37, sig53])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_0 : tab_m5_6_0.all (checkedFront run_m5_6) = true := by
  decide +kernel

def tab_m5_6_1 : List Frontier :=
  [([], [sig70, 0, sig14, sig74, sig37, sig53]),
   ([], [sig70, 0, sig94, sig14, sig74, sig37, sig53]),
   ([], [sig119, 0, sig14, sig74, sig94, sig53]),
   ([], [sig119, 0, sig37, sig14, sig74, sig94, sig53]),
   ([], [sig113, 0, sig14, sig74, sig94, sig37]),
   ([], [sig113, 0, sig53, sig14, sig74, sig94, sig37]),
   ([], [sig0, sig14, sig74, 0, sig94, sig37, sig53]),
   ([], [sig80, sig74, 0, sig94, sig37, sig53]),
   ([], [sig80, sig14, sig74, 0, sig94, sig37, sig53]),
   ([], [sig10, sig14, sig94, 0, sig74, sig37, sig53])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_1 : tab_m5_6_1.all (checkedFront run_m5_6) = true := by
  decide +kernel

def tab_m5_6_2 : List Frontier :=
  [([], [sig100, sig14, 0, sig74, sig37, sig53]),
   ([], [sig100, sig94, 0, sig74, sig37, sig53]),
   ([], [sig100, sig14, sig94, 0, sig74, sig37, sig53]),
   ([], [sig13, sig37, 0, sig74, sig94, sig53]),
   ([], [sig13, sig14, sig37, 0, sig74, sig94, sig53]),
   ([], [sig41, sig14, 0, sig74, sig94, sig53]),
   ([], [sig41, sig14, sig37, 0, sig74, sig94, sig53]),
   ([], [sig1, sig14, sig53, 0, sig74, sig94, sig37]),
   ([], [sig58, sig53, 0, sig74, sig94, sig37]),
   ([], [sig58, sig14, sig53, 0, sig74, sig94, sig37])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_2 : tab_m5_6_2.all (checkedFront run_m5_6) = true := by
  decide +kernel

def tab_m5_6_3 : List Frontier :=
  [([], [sig29, sig74, 0, sig14, sig37, sig53]),
   ([], [sig29, sig74, sig94, 0, sig14, sig37, sig53]),
   ([], [sig124, sig94, 0, sig14, sig37, sig53]),
   ([], [sig124, sig74, sig94, 0, sig14, sig37, sig53]),
   ([], [sig35, sig74, sig37, 0, sig14, sig94, sig53]),
   ([], [sig79, sig74, sig37, 0, sig14, sig94, sig53]),
   ([], [sig52, sig74, sig53, 0, sig14, sig94, sig37]),
   ([], [sig77, sig74, sig53, 0, sig14, sig94, sig37]),
   ([], [sig4, sig94, sig37, 0, sig14, sig74, sig53])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_3 : tab_m5_6_3.all (checkedFront run_m5_6) = true := by
  decide +kernel

def tab_m5_6_4 : List Frontier :=
  [([], [sig111, sig37, 0, sig14, sig74, sig53]),
   ([], [sig111, sig94, sig37, 0, sig14, sig74, sig53]),
   ([], [sig5, sig94, sig53, 0, sig14, sig74, sig37]),
   ([], [sig117, sig53, 0, sig14, sig74, sig37]),
   ([], [sig117, sig94, sig53, 0, sig14, sig74, sig37]),
   ([], [sig7, sig37, sig53, 0, sig14, sig74, sig94])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_4 : tab_m5_6_4.all (checkedFront run_m5_6) = true := by
  decide +kernel

def tab_m5_6_5 : List Frontier :=
  [([], [sig69, sig37, 0, sig14, sig74, sig94]),
   ([], [sig69, sig53, 0, sig14, sig74, sig94]),
   ([], [sig69, sig37, sig53, 0, sig14, sig74, sig94])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_m5_6_5 : tab_m5_6_5.all (checkedFront run_m5_6) = true := by
  decide +kernel

def table_m5_6 : List Frontier :=
  tab_m5_6_0 ++ tab_m5_6_1 ++ tab_m5_6_2 ++ tab_m5_6_3 ++ tab_m5_6_4 ++ tab_m5_6_5

theorem all_m5_6 : table_m5_6.all (checkedFront run_m5_6) = true := by
  simp only [table_m5_6, List.all_append, checked_m5_6_0, checked_m5_6_1, checked_m5_6_2, checked_m5_6_3, checked_m5_6_4, checked_m5_6_5, Bool.and_self]

def cut_m5_6 := skipKnown table_m5_6 run_m5_6
theorem cut_m5_6_eq : cut_m5_6 = replay m5 (clip m5 exactGoal) 6 :=
  (skipKnown_eq table_m5_6 run_m5_6 all_m5_6).trans run_m5_6_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem verified_m5 : rootCheck m5 (clip m5 exactGoal) 7 [] (minorFrontier m5) = false := by
  rw [← rootWith_eq m5 (clip m5 exactGoal) 7 [] (minorFrontier m5)
    (descend m5 (clip m5 exactGoal) 6 cut_m5_6) (descend_eq m5 (clip m5 exactGoal) 6 cut_m5_6 cut_m5_6_eq)]
  decide +kernel

def run_full_7 := replay top (clip top exactGoal) 7
theorem run_full_7_eq : run_full_7 = replay top (clip top exactGoal) 7 := rfl

def tab_full_7_0 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig26, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig26, sig122, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig75, sig122, sig76, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig123, sig76, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig123, sig122, sig76, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig93, sig122, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig93, sig122, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig126, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig126, sig122, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig122, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig76, sig122, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig122, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig97, sig122, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig122, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig97, sig122, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig122, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig76, sig97, sig122, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig122, 0, sig97, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_0 : tab_full_7_0.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_1 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig76, 0, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig76, sig91, 0, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig25, sig91, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig25, sig91, sig26, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig92, sig91, sig26, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig87, sig91, sig97, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, sig91, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, sig97, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, sig91, sig97, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig91, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig26, sig91, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig91, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig97, sig91, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_1 : tab_full_7_1.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_2 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig10, sig26, sig97, sig91, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig91, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig91, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig97, sig91, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig91, 0, sig97, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig91, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig25, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig25, sig91, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig25, sig26, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig92, sig26, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig87, sig97, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, sig91, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig108, sig97, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig91, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig91, sig76, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_2 : tab_full_7_2.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_3 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig26, sig91, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig91, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig91, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig26, sig91, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig91, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig91, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig97, sig91, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig91, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig91, 0, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig91, 0, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig91, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig91, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig91, 0, sig76, sig97, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_3 : tab_full_7_3.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_4 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig91, 0, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig97, 0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig97, sig71, 0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig23, sig71, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig23, sig71, sig26, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig73, sig26, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig73, sig71, sig26, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, sig71, 0, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_4 : tab_full_7_4.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_5 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig67, sig76, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, sig71, sig76, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig82, sig71, sig76, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig72, 0, sig26, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig72, sig71, 0, sig26, sig76, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_5 : tab_full_7_5.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_6 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig71, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig26, sig71, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig71, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig76, sig71, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig26, sig76, sig71, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig71, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig26, sig76, sig71, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig71, 0, sig76, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_6 : tab_full_7_6.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_7 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig71, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig71, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig23, 0, sig97, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig23, sig71, 0, sig97, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig23, sig26, 0, sig97, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig73, sig26, 0, sig97, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, 0, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, sig71, 0, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig67, sig76, 0, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig82, sig76, 0, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig72, 0, sig97, sig26, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig72, sig71, 0, sig97, sig26, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig71, sig97, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig71, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig10, sig26, sig71, 0, sig76, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_7 : tab_full_7_7.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_8 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig71, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig71, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig71, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig71, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig71, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig71, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig76, sig71, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig71, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig71, 0, sig97, sig76, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig71, 0, sig97, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig71, 0, sig97, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig130, 0, sig26, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig98, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig98, sig0, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig98, sig97, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig40, sig26, sig76, 0, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig40, sig0, sig26, sig76, 0, sig97, sig55, sig19]),
   ([(m3, 1), (m4, 0), (m5, 1)], [sig56, sig26, sig76, 0, sig97, sig39, sig19]),
   ([(m3, 1), (m4, 0), (m5, 1)], [sig56, sig0, sig26, sig76, 0, sig97, sig39, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_8 : tab_full_7_8.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_9 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig20, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig20, sig0, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig26, sig0, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig0, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig0, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig0, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig0, sig76, 0, sig97, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig0, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig0, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig0, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig0, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig0, sig26, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig86, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig86, sig83, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig32, sig83, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig32, sig83, sig97, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig129, sig97, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig129, sig83, sig97, sig76, 0, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_9 : tab_full_7_9.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_10 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig83, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig83, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, sig76, 0, sig83, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig83, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig97, sig83, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig83, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig76, sig97, sig83, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig83, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig83, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig97, sig83, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig86, 0, sig26, sig76, sig97, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_10 : tab_full_7_10.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_11 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig32, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig32, sig83, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig32, sig97, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig129, sig97, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig83, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig26, sig83, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig76, sig83, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig83, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig10, sig97, sig83, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig83, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig83, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig83, sig76, 0, sig97, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig83, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig83, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig83, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig83, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig83, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig83, sig26, 0, sig97, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_11 : tab_full_7_11.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_12 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig83, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig68, 0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig68, sig106, 0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig30, sig76, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig30, sig106, sig76, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig129, sig106, sig76, sig26, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig106, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, sig26, 0, sig106, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig26, sig76, sig106, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig26, sig76, sig106, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig106, 0, sig76, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig106, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig106, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig76, sig106, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig106, sig26, 0, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_12 : tab_full_7_12.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_13 : List Frontier :=
  [([(m3, 0), (m4, 1), (m5, 1)], [sig115, 0, sig26, sig76, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig115, sig45, 0, sig26, sig76, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig36, sig45, sig76, sig26, 0, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig84, sig45, sig76, sig26, 0, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig11, sig45, sig97, sig26, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig114, sig45, sig26, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig114, sig45, sig97, sig26, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig46, sig45, sig26, 0, sig76, sig97, sig55]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig122, 0, sig45, sig76, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig122, sig26, 0, sig45, sig76, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig0, sig26, sig76, sig45, 0, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig83, sig26, sig76, sig45, 0, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig10, sig26, sig97, sig45, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig106, sig26, sig45, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig106, sig26, sig97, sig45, 0, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig28, sig26, sig45, 0, sig76, sig97, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_13 : tab_full_7_13.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_14 : List Frontier :=
  [([(m3, 0), (m4, 1), (m5, 1)], [sig91, 0, sig45, sig26, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig91, 0, sig76, sig45, sig26, sig97, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig71, 0, sig45, sig26, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig71, 0, sig97, sig45, sig26, sig76, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig29, sig76, sig45, sig26, 0, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig29, sig76, sig97, sig45, sig26, 0, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig125, sig97, sig45, sig26, 0, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig125, sig76, sig97, sig45, sig26, 0, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig81, sig76, sig45, sig26, 0, sig97, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig121, 0, sig26, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig121, sig28, 0, sig26, sig76, sig97, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_14 : tab_full_7_14.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_15 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig3, sig28, sig76, sig26, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig76, sig26, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig28, sig76, sig26, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig12, sig97, sig26, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig12, sig28, sig97, sig26, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig107, sig28, sig26, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig107, sig28, sig97, sig26, 0, sig76, sig39, sig55]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig46, sig28, sig26, 0, sig76, sig97, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig122, 0, sig28, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig122, sig26, 0, sig28, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig0, sig26, sig76, sig28, 0, sig97, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_15 : tab_full_7_15.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_16 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig83, sig76, sig28, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig83, sig26, sig76, sig28, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig10, sig26, sig97, sig28, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig106, sig26, sig28, 0, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig106, sig26, sig97, sig28, 0, sig76, sig39, sig55]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig45, sig26, sig28, 0, sig76, sig97, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig91, 0, sig28, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig91, 0, sig76, sig28, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig71, 0, sig28, sig26, sig76, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig71, 0, sig97, sig28, sig26, sig76, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_16 : tab_full_7_16.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_17 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig29, sig76, sig28, sig26, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig29, sig76, sig97, sig28, sig26, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig125, sig97, sig28, sig26, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig125, sig76, sig97, sig28, sig26, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig120, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig120, sig29, 0, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig29, sig76, 0, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_17 : tab_full_7_17.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_18 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig29, sig26, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig49, sig76, 0, sig26, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_18 : tab_full_7_18.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_19 : List Frontier :=
  [([(m3, 0), (m4, 1), (m5, 1)], [sig49, sig29, sig76, 0, sig26, sig55, sig19]),
   ([(m3, 1), (m4, 0), (m5, 1)], [sig64, sig76, 0, sig26, sig39, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_19 : tab_full_7_19.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_20 : List Frontier :=
  [([(m3, 1), (m4, 0), (m5, 1)], [sig64, sig29, sig76, 0, sig26, sig39, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig33, sig29, sig76, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig29, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_20 : tab_full_7_20.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_21 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig91, sig76, 0, sig29, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig76, sig26, sig29, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig29, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig26, sig29, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig29, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig29, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig26, sig29, sig76, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_21 : tab_full_7_21.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_22 : List Frontier :=
  [([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig29, sig76, 0, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig29, sig76, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig120, 0, sig76, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig76, sig97, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig29, sig76, sig97, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig34, sig26, sig76, sig97, 0, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig49, sig76, sig97, 0, sig26, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig49, sig29, sig76, sig97, 0, sig26, sig55, sig19]),
   ([(m3, 1), (m4, 0), (m5, 1)], [sig64, sig76, sig97, 0, sig26, sig39, sig19]),
   ([(m3, 1), (m4, 0), (m5, 1)], [sig64, sig29, sig76, sig97, 0, sig26, sig39, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_22 : tab_full_7_22.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_23 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig33, sig76, sig97, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig33, sig29, sig76, sig97, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig76, sig29, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, sig29, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig29, sig97, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, sig29, sig97, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, sig29, sig97, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig29, sig76, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig10, sig26, sig29, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, sig29, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig29, sig76, 0, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig29, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, sig29, sig76, sig97, 0, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, sig29, sig76, sig97, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig88, 0, sig76, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig88, sig81, 0, sig76, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig16, sig81, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig85, sig81, sig26, sig76, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig31, sig81, sig76, 0, sig26, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_23 : tab_full_7_23.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_24 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig31, sig97, sig76, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig31, sig81, sig97, sig76, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig128, sig81, sig97, sig76, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig91, 0, sig81, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig91, sig76, 0, sig81, sig26, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig0, sig76, sig26, sig81, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig83, sig76, sig81, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig83, sig76, sig26, sig81, 0, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig29, sig76, sig81, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig29, sig76, sig97, sig81, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig125, sig76, sig97, sig81, 0, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig122, 0, sig81, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig122, 0, sig26, sig81, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig71, 0, sig81, sig76, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig71, 0, sig97, sig81, sig76, sig26, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig10, sig26, sig97, sig81, sig76, 0, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_24 : tab_full_7_24.all (checkedFront run_full_7) = true := by
  decide +kernel

def tab_full_7_25 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig106, sig26, sig81, sig76, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig106, sig97, sig81, sig76, 0, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig106, sig26, sig97, sig81, sig76, 0, sig39, sig55]),
   ([(m3, 0), (m4, 1), (m5, 0)], [sig45, sig26, sig81, sig76, 0, sig97, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_7_25 : tab_full_7_25.all (checkedFront run_full_7) = true := by
  decide +kernel

def table_full_7 : List Frontier :=
  tab_full_7_0 ++ tab_full_7_1 ++ tab_full_7_2 ++ tab_full_7_3 ++ tab_full_7_4 ++ tab_full_7_5 ++ tab_full_7_6 ++ tab_full_7_7 ++ tab_full_7_8 ++ tab_full_7_9 ++ tab_full_7_10 ++ tab_full_7_11 ++ tab_full_7_12 ++ tab_full_7_13 ++ tab_full_7_14 ++ tab_full_7_15 ++ tab_full_7_16 ++ tab_full_7_17 ++ tab_full_7_18 ++ tab_full_7_19 ++ tab_full_7_20 ++ tab_full_7_21 ++ tab_full_7_22 ++ tab_full_7_23 ++ tab_full_7_24 ++ tab_full_7_25

theorem all_full_7 : table_full_7.all (checkedFront run_full_7) = true := by
  simp only [table_full_7, List.all_append, checked_full_7_0, checked_full_7_1, checked_full_7_2, checked_full_7_3, checked_full_7_4, checked_full_7_5, checked_full_7_6, checked_full_7_7, checked_full_7_8, checked_full_7_9, checked_full_7_10, checked_full_7_11, checked_full_7_12, checked_full_7_13, checked_full_7_14, checked_full_7_15, checked_full_7_16, checked_full_7_17, checked_full_7_18, checked_full_7_19, checked_full_7_20, checked_full_7_21, checked_full_7_22, checked_full_7_23, checked_full_7_24, checked_full_7_25, Bool.and_self]

def cut_full_7 := skipKnown table_full_7 run_full_7
theorem cut_full_7_eq : cut_full_7 = replay top (clip top exactGoal) 7 :=
  (skipKnown_eq table_full_7 run_full_7 all_full_7).trans run_full_7_eq

def run_full_8 := descend top (clip top exactGoal) 7 cut_full_7
theorem run_full_8_eq : run_full_8 = replay top (clip top exactGoal) 8 :=
  descend_eq top (clip top exactGoal) 7 cut_full_7 cut_full_7_eq

def tab_full_8_0 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig76, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig122, 0, sig26, sig76, sig97, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_0 : tab_full_8_0.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_1 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig91, 0, sig76, sig26, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig26, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig71, 0, sig97, sig26, sig76, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_1 : tab_full_8_1.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_2 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig0, sig26, sig76, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig76, 0, sig97, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig83, sig26, sig76, 0, sig97, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_2 : tab_full_8_2.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_3 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig10, sig26, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, 0, sig76, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_3 : tab_full_8_3.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_4 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig106, sig26, sig97, 0, sig76, sig39, sig55, sig19]),
   ([(m3, 0), (m4, 1), (m5, 1)], [sig45, sig26, 0, sig76, sig97, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_4 : tab_full_8_4.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_5 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 0)], [sig28, sig26, 0, sig76, sig97, sig39, sig55]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 1)], [sig29, sig76, sig97, 0, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_5 : tab_full_8_5.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_6 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig97, 0, sig26, sig39, sig55, sig19])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_6 : tab_full_8_6.all (checkedFront run_full_8) = true := by
  decide +kernel

def tab_full_8_7 : List Frontier :=
  [([(m3, 1), (m4, 1), (m5, 1)], [sig125, sig76, sig97, 0, sig26, sig39, sig55, sig19]),
   ([(m3, 1), (m4, 1), (m5, 0)], [sig81, sig76, 0, sig26, sig97, sig39, sig55])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked_full_8_7 : tab_full_8_7.all (checkedFront run_full_8) = true := by
  decide +kernel

def table_full_8 : List Frontier :=
  tab_full_8_0 ++ tab_full_8_1 ++ tab_full_8_2 ++ tab_full_8_3 ++ tab_full_8_4 ++ tab_full_8_5 ++ tab_full_8_6 ++ tab_full_8_7

theorem all_full_8 : table_full_8.all (checkedFront run_full_8) = true := by
  simp only [table_full_8, List.all_append, checked_full_8_0, checked_full_8_1, checked_full_8_2, checked_full_8_3, checked_full_8_4, checked_full_8_5, checked_full_8_6, checked_full_8_7, Bool.and_self]

def cut_full_8 := skipKnown table_full_8 run_full_8
theorem cut_full_8_eq : cut_full_8 = replay top (clip top exactGoal) 8 :=
  (skipKnown_eq table_full_8 run_full_8 all_full_8).trans run_full_8_eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem verified_full : rootCheck top (clip top exactGoal) 9 fullGrants inputFrontier = false := by
  rw [← rootWith_eq top (clip top exactGoal) 9 fullGrants inputFrontier
    (descend top (clip top exactGoal) 8 cut_full_8) (descend_eq top (clip top exactGoal) 8 cut_full_8 cut_full_8_eq)]
  decide +kernel

end PEqualNP.Outside.L_meta_60617_aux

theorem PEqualNP.Outside.L_meta_60617 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧
      ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (18221 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hC, hs, hrep⟩
  exact PEqualNP.Outside.L_meta_60617_aux.lower
    PEqualNP.Outside.L_meta_60617_aux.verified_m3 PEqualNP.Outside.L_meta_60617_aux.verified_m4
    PEqualNP.Outside.L_meta_60617_aux.verified_m5 PEqualNP.Outside.L_meta_60617_aux.verified_full C hC hs hrep
