import PEqualNP.Defs

-- The live-frontier argument is adapted from L-meta-6341, using a new table and replay.
-- Each deleted column requires a separate live input. After projection, the count of
-- live signals that vanish can decrease only at a gate removed from the projected budget.

namespace PEqualNP.Outside.L_meta_60776_aux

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

theorem swap_two {ops : α → α → Finset α} {goal : α}
    {g₁ g₂ : α × α × α} {gs : List (α × α × α)} {s₀ : Finset α}
    (h : liveChain ops goal (g₁ :: g₂ :: gs) s₀)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (g₂ :: g₁ :: gs) s₀ ∨ build ops goal (gs.length + 1) s₀ := by
  rcases g₁ with ⟨a₁, b₁, z₁⟩
  rcases g₂ with ⟨a₂, b₂, z₂⟩
  rcases h with ⟨ha₁, hb₁, hab₁, hz₁, hout₁, rest₁, hs₀,
                 ha₂, hb₂, hab₂, hz₂, hout₂, rest₂, hs₁, tail⟩
  dsimp only at h1 h2
  have hz₁_r₂ : z₁ ∈ rest₂ := by
    have hm : z₁ ∈ insert a₂ (insert b₂ rest₂) := hs₁ ▸ Finset.mem_insert_self z₁ rest₁
    rcases Finset.mem_insert.mp hm with h | hm
    · exact absurd h.symm h1
    · rcases Finset.mem_insert.mp hm with h | hm
      · exact absurd h.symm h2
      · exact hm
  let core := rest₂.erase z₁
  have hcore_eq : insert z₁ core = rest₂ := Finset.insert_erase hz₁_r₂
  have hz₁_core : z₁ ∉ core := Finset.notMem_erase z₁ rest₂
  have hz₁_r₁ : z₁ ∉ rest₁ := fun hm => hout₁ (hs₀ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hr₁ : rest₁ = insert a₂ (insert b₂ core) := by
    ext u
    by_cases hu : u = z₁
    · subst hu
      simp [hz₁_r₁, h1.symm, h2.symm, hz₁_core]
    · have hmem : u ∈ insert z₁ rest₁ ↔ u ∈ insert a₂ (insert b₂ (insert z₁ core)) := by
        rw [hcore_eq, hs₁]
      simp [hu] at hmem
      simpa using hmem
  by_cases hz₂_s₀ : z₂ ∈ s₀
  · right
    refine Or.inr ⟨a₁, ha₁, b₁, hb₁, hab₁, z₁, hz₁, build_mono ?_ (chain_to_build tail)⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_insert_of_mem hz₂_s₀
    · rw [← hcore_eq] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u s₀
      · rw [hs₀, hr₁]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))))
  · left
    have hs₀' : s₀ = insert a₂ (insert b₂ (insert a₁ (insert b₁ core))) := by
      rw [hs₀, hr₁]
      ext u; simp [or_left_comm]
    have ha₂_s₀ : a₂ ∈ s₀ := by rw [hs₀']; simp
    have hb₂_s₀ : b₂ ∈ s₀ := by rw [hs₀']; simp
    have hz₁_ne_z₂ : z₁ ≠ z₂ := fun heq => hout₂ (heq ▸ Finset.mem_insert_self z₁ rest₁)
    have hs₁' : insert z₂ (insert a₁ (insert b₁ core)) = insert a₁ (insert b₁ (insert z₂ core)) := by
      ext u; simp [or_left_comm]
    have hz₁_out' : z₁ ∉ insert z₂ (insert a₁ (insert b₁ core)) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | hm
      · exact hz₁_ne_z₂ h
      · exact hout₁ (hs₀' ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    refine ⟨ha₂_s₀, hb₂_s₀, hab₂, hz₂, hz₂_s₀, insert a₁ (insert b₁ core), hs₀',
            by rw [hs₁']; simp, by rw [hs₁']; simp, hab₁, hz₁, hz₁_out', insert z₂ core, hs₁', ?_⟩
    have hs₂' : insert z₁ (insert z₂ core) = insert z₂ rest₂ := by
      rw [← hcore_eq, Finset.insert_comm]
    simpa only [hs₂'] using tail

def chainOrd (key : α → ℕ) : ℕ → List (α × α × α) → Prop
  | _, [] => True
  | last, (a, b, z) :: gs =>
    (key a = last ∨ key b = last ∨ last ≤ key z) ∧ chainOrd key (key z) gs

def invCount (key : α → ℕ) : List (α × α × α) → ℕ
  | [] => 0
  | g :: gs => (gs.filter (fun h => decide (key h.2.2 < key g.2.2))).length + invCount key gs

theorem invCount_swap_lt (key : α → ℕ) (pre suf : List (α × α × α)) (g₁ g₂ : α × α × α)
    (hlt : key g₂.2.2 < key g₁.2.2) :
    invCount key (pre ++ g₂ :: g₁ :: suf) < invCount key (pre ++ g₁ :: g₂ :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, invCount, List.filter_cons]
    have h1 : decide (key g₂.2.2 < key g₁.2.2) = true := decide_eq_true hlt
    have h2 : decide (key g₁.2.2 < key g₂.2.2) = false := decide_eq_false (by omega)
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
    omega
  | cons x xs ih =>
    simp only [List.cons_append, invCount]
    have hperm : (xs ++ g₂ :: g₁ :: suf).Perm (xs ++ g₁ :: g₂ :: suf) :=
      List.Perm.append_left xs (List.Perm.swap g₁ g₂ suf)
    have hlen : ((xs ++ g₂ :: g₁ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length =
                ((xs ++ g₁ :: g₂ :: suf).filter (fun h => decide (key h.2.2 < key x.2.2))).length :=
      (hperm.filter _).length_eq
    omega

theorem swap_in_chain {ops : α → α → Finset α} {goal : α}
    (pre : List (α × α × α)) (g₁ g₂ : α × α × α) (suf : List (α × α × α)) {s : Finset α}
    (h : liveChain ops goal (pre ++ g₁ :: g₂ :: suf) s)
    (h1 : g₂.1 ≠ g₁.2.2) (h2 : g₂.2.1 ≠ g₁.2.2) :
    liveChain ops goal (pre ++ g₂ :: g₁ :: suf) s ∨ build ops goal (pre.length + suf.length + 1) s := by
  induction pre generalizing s with
  | nil =>
    simpa using swap_two h h1 h2
  | cons g pre ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨ha, hb, hab, hz, hout, rest, hs, tail⟩
    rcases ih tail with hswap | hshort
    · exact Or.inl ⟨ha, hb, hab, hz, hout, rest, hs, hswap⟩
    · right
      have hlen : ((a, b, z) :: pre).length + suf.length + 1 = (pre.length + suf.length + 1) + 1 := by
        simp; omega
      rw [hlen]
      refine Or.inr ⟨a, ha, b, hb, hab, z, hz, build_mono ?_ hshort⟩
      intro u hu
      rw [hs]
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Finset.mem_insert_self u _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

omit [DecidableEq α] in
theorem find_violation (key : α → ℕ) (last : ℕ) (gs : List (α × α × α))
    (hstart : ∀ g gs', gs = g :: gs' → key g.1 = last ∨ key g.2.1 = last ∨ last ≤ key g.2.2) :
    chainOrd key last gs ∨
    ∃ pre g₁ g₂ suf, gs = pre ++ g₁ :: g₂ :: suf ∧
      key g₂.1 ≠ key g₁.2.2 ∧ key g₂.2.1 ≠ key g₁.2.2 ∧ key g₂.2.2 < key g₁.2.2 := by
  induction gs generalizing last with
  | nil => exact Or.inl trivial
  | cons g₁ rest ih =>
    have hg₁ := hstart g₁ rest rfl
    cases rest with
    | nil => exact Or.inl ⟨hg₁, trivial⟩
    | cons g₂ suf =>
      by_cases hok : key g₂.1 = key g₁.2.2 ∨ key g₂.2.1 = key g₁.2.2 ∨ key g₁.2.2 ≤ key g₂.2.2
      · rcases ih (key g₁.2.2) (fun g gs' heq => by cases heq; exact hok) with hord | ⟨pre, a, b, s', heq, h1, h2, hlt⟩
        · exact Or.inl ⟨hg₁, hord⟩
        · exact Or.inr ⟨g₁ :: pre, a, b, s', by simp [heq], h1, h2, hlt⟩
      · push_neg at hok
        exact Or.inr ⟨[], g₁, g₂, suf, rfl, hok.1, hok.2.1, hok.2.2⟩

theorem normalize_aux {ops : α → α → Finset α} {goal : α} (key : α → ℕ) (av : Finset α) :
    ∀ (m inv : ℕ) (gs : List (α × α × α)) (s : Finset α),
      gs.length ≤ m → invCount key gs ≤ inv → s ⊆ av → liveChain ops goal gs s →
      ∃ gs' : List (α × α × α), gs'.length ≤ m ∧ chainOrd key 0 gs' ∧
        ∃ s' ⊆ av, liveChain ops goal gs' s' := by
  intro m
  induction m with
  | zero =>
    intro inv gs s hlen _ hsub hrun
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    exact ⟨[], Nat.le_refl 0, trivial, s, hsub, hrun⟩
  | succ m ihm =>
    intro inv
    induction inv with
    | zero =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · exfalso
        have hpos : 0 < invCount key (pre ++ g₁ :: g₂ :: suf) :=
          Nat.lt_of_le_of_lt (Nat.zero_le _) (invCount_swap_lt key pre suf g₁ g₂ hlt)
        omega
    | succ inv ihi =>
      intro gs s hlen hinv hsub hrun
      rcases find_violation key 0 gs (fun _ _ _ => Or.inr (Or.inr (Nat.zero_le _))) with
        hord | ⟨pre, g₁, g₂, suf, rfl, h1, h2, hlt⟩
      · exact ⟨gs, hlen, hord, s, hsub, hrun⟩
      · have hne1 : g₂.1 ≠ g₁.2.2 := fun heq => h1 (congrArg key heq)
        have hne2 : g₂.2.1 ≠ g₁.2.2 := fun heq => h2 (congrArg key heq)
        rcases swap_in_chain pre g₁ g₂ suf hrun hne1 hne2 with hswap | hshort
        · have hlt' := invCount_swap_lt key pre suf g₁ g₂ hlt
          have hlen' : (pre ++ g₂ :: g₁ :: suf).length ≤ m + 1 := by
            simp only [List.length_append, List.length_cons] at hlen ⊢; omega
          exact ihi (pre ++ g₂ :: g₁ :: suf) s hlen' (by omega) hsub hswap
        · have hbm : build ops goal m av := by
            have hle : pre.length + suf.length + 1 ≤ m := by
              simp only [List.length_append, List.length_cons] at hlen; omega
            have hb1 : build ops goal (pre.length + suf.length + 1) av := build_mono hsub hshort
            clear hshort hsub hrun hlen ihm ihi hinv h1 h2 hlt hne1 hne2
            induction hle with
            | refl => exact hb1
            | step _ ih => exact Or.inl ih
          obtain ⟨gs', hlen', s', hsub', hrun'⟩ := compress_chain hbm
          obtain ⟨gs'', hlen'', hord'', s'', hsub'', hrun''⟩ :=
            ihm (invCount key gs') gs' s' hlen' (Nat.le_refl _) hsub' hrun'
          exact ⟨gs'', Nat.le_succ_of_le hlen'', hord'', s'', hsub'', hrun''⟩

theorem normalize_build {ops : α → α → Finset α} {goal : α} (key : α → ℕ)
    {k : ℕ} {av : Finset α} (h : build ops goal k av) :
    ∃ gs : List (α × α × α), gs.length ≤ k ∧ chainOrd key 0 gs ∧
      ∃ s ⊆ av, liveChain ops goal gs s := by
  obtain ⟨gs, hlen, s, hsub, hrun⟩ := compress_chain h
  exact normalize_aux key av k (invCount key gs) gs s hlen (Nat.le_refl _) hsub hrun

end Live

abbrev W := BitVec 128

def truthOps {width : Nat} (x y : BitVec width) : List (BitVec width) :=
  [x &&& y, x ||| y].filter (fun z => z != 0 && z != BitVec.allOnes width)

abbrev ops (x y : W) : List W := truthOps x y

def sep (x : W) : BitVec 64 := ((x >>> 64) &&& ~~~x).setWidth 64

def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def word (hi lo : Nat) : W := BitVec.ofNat 64 hi ++ BitVec.ofNat 64 lo

def rawInputs : List W :=
  [(word 16777215 72340172838076673), (word 1099494850560 434041037028460038), (word 72056494526300160 1736164148113840152), (word 18374686479671623680 16204198715729174752), (word 18374686483949814015 578721382704613384), (word 281470681808640 2314885530818453536), (word 71776119061217280 4846791580151137091), (word 16711680 10706345580035347604)]

def inputs : List W := rawInputs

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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (64 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (64 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 64, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 128 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {gs : List (W × W × W)} {ws : List W} (h : liveChain basicOps goal gs ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := chain_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, truthOps, BitVec.and_comm, BitVec.or_comm]

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Compile

variable {width : Nat}

abbrev truthSet (a b : BitVec width) : Finset (BitVec width) := (truthOps a b).toFinset

private def possible (w : List (BitVec width)) (z : (BitVec width)) : Bool :=
  z == 0 || z == BitVec.allOnes width || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin width) (z : (BitVec width)) : Bool := z[k.val]

private theorem read_bit (w : List (BitVec width)) (i : ℕ) (k : Fin width) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List (BitVec width)) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List (BitVec width)} {x : (BitVec width)} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List (BitVec width)} {x y : (BitVec width)} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List (BitVec width)) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes width, by simp [possible], by intro k; simp [step, GateOp.eval, bit]⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset (BitVec width)) (w : List (BitVec width)) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes width ∨ u ∈ available

theorem classify {available : Finset (BitVec width)} {ws : List (BitVec width)} (hw : represents available ws)
    {z : (BitVec width)} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes width ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ truthSet a b := by
  have lift {t : (BitVec width)} (h : t = 0 ∨ t = BitVec.allOnes width ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes width ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ truthSet a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x &&& y = 0
      · exact .inl h0
      · by_cases h1 : x &&& y = BitVec.allOnes width
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [truthSet, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : (BitVec width)) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : (BitVec width)) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · by_cases h0 : x ||| y = 0
      · exact .inl h0
      · by_cases h1 : x ||| y = BitVec.allOnes width
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by
            simp only [truthSet, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
              List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
            exact ⟨by simp, h0, h1⟩⟩))

private theorem compile (goal : BitVec width) (goalNonzero : goal ≠ 0)
    (goalNotFull : goal ≠ BitVec.allOnes width) (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List (BitVec width)) (av : Finset (BitVec width)) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build truthSet goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim (goalNonzero hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim (goalNonzero h)
      · exact False.elim (goalNotFull h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes width ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

end Compile

def dispatch (extra last : ℕ) (next : ℕ → ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    if w == a || w == b || r.elem w || (a.toNat != last && b.toNat != last && w.toNat < last) then false
    else
      let v := sep w ||| base
      let wn := w.toNat
      ((v == -1) && next extra wn (w :: r)) ||
      ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) wn (w :: a :: r)) ||
                         ((v ||| sep b == -1) && next (extra - 1) wn (w :: b :: r)))) ||
      ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) wn (w :: a :: b :: r))

def optimized : ℕ → ℕ → ℕ → List W → Bool
  | 0, _, _, ws => ws == [goal]
  | 1, _, _, [a] => a == goal
  | 1, _, _, [a, b] => (a &&& b == goal) || (a ||| b == goal)
  | 1, _, _, _ => false
  | 2, _, _, [a] => a == goal
  | 2, _, _, [a, b] => a == goal || b == goal || (a &&& b == goal) || (a ||| b == goal)
  | 2, _, _, [a, b, c] =>
    (a &&& b &&& c == goal) || (a ||| b ||| c == goal) ||
    ((a &&& b) ||| c == goal) || ((a ||| b) &&& c == goal) ||
    ((a &&& c) ||| b == goal) || ((a ||| c) &&& b == goal) ||
    ((b &&& c) ||| a == goal) || ((b ||| c) &&& a == goal)
  | 2, _, _, _ => false
  | k + 3, extra, last, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra last (optimized (k + 2)) a b r)

theorem dispatch_complete {k extra last : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hna : z ≠ a) (hnb : z ≠ b) (hnr : z ∉ r)
    (hord : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat)
    (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) z.toNat (z :: kept) = true) :
    dispatch extra last next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  have hordb : (a.toNat != last && b.toNat != last && decide (z.toNat < last)) = false := by
    rcases hord with h | h | h
    · simp [h]
    · simp [h]
    · have : ¬ (z.toNat < last) := by omega
      simp [this]
  have hcond : (z == a || z == b || r.elem z || (a.toNat != last && b.toNat != last && decide (z.toNat < last))) = false := by
    simp [hna, hnb, hnr, hordb]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem chain_one_pair {a b : W} {gs : List (W × W × W)}
    (h : liveChain basicOps goal gs {a, b}) (hab : a ≠ b) (hlen : gs.length ≤ 1) :
    goal ∈ basicOps a b := by
  cases gs with
  | nil =>
    change ({a, b} : Finset W) = {goal} at h
    have hc := congrArg Finset.card h
    rw [Finset.card_pair hab, Finset.card_singleton] at hc
    omega
  | cons g gs' =>
    cases gs' with
    | cons => simp at hlen
    | nil =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      change insert z rest = {goal} at tail
      have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzg ▸ hz
      · rw [ops_swap]; exact hzg ▸ hz

theorem optimized_one {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 1) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 1 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := by
        have hm : a ∈ ({goal} : Finset W) := h ▸ Finset.mem_singleton_self a
        exact Finset.mem_singleton.mp hm
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    have hzg := chain_one_pair h hab hlen
    simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hzg
    simp only [optimized, Bool.or_eq_true, beq_iff_eq]
    exact hzg.1.imp Eq.symm Eq.symm
  | _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem abs_ops {a b z : W} (hz : z ∈ basicOps a b) (w : W) (hw : w ∈ basicOps z a ∨ w ∈ basicOps z b) :
    w = a ∨ w = b ∨ w = (a &&& b) ∨ w = (a ||| b) := by
  simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hz hw
  rcases hz.1 with rfl | rfl <;> rcases hw with (⟨rfl | rfl, _⟩) | (⟨rfl | rfl, _⟩)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; left; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)
  · right; right; right; ext i hi; simp; try (cases a[i] <;> cases b[i] <;> simp)

theorem optimized_two {ws : List W} {extra last : ℕ} {gs : List (W × W × W)}
    (hn : ws.Nodup) (hlen : gs.length ≤ 2) (h : liveChain basicOps goal gs ws.toFinset) :
    optimized 2 extra last ws = true := by
  have hc := chain_card h
  rw [List.toFinset_card_of_nodup hn] at hc
  match ws, hn, hc, h with
  | [], _, _, h =>
    cases gs with
    | nil => change ∅ = {goal} at h; simp at h
    | cons g _ => rcases g with ⟨a, _, _⟩; exact absurd h.1 (by simp)
  | [a], hn, _, h =>
    cases gs with
    | nil =>
      have : a = goal := Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a)
      simp [optimized, this]
    | cons g _ =>
      rcases g with ⟨x, y, _⟩
      rcases h with ⟨hx, hy, hxy, _⟩
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy
  | [a, b], hn, _, h =>
    have hab : a ≠ b := (List.nodup_cons.mp hn).1 ∘ List.mem_singleton.mpr
    have hset : ([a, b] : List W).toFinset = {a, b} := by simp
    rw [hset] at h
    cases gs with
    | nil =>
      change ({a, b} : Finset W) = {goal} at h
      have hcard := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_singleton] at hcard
      omega
    | cons g gs' =>
      rcases g with ⟨x, y, z⟩
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hxy_ab : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      have hz_ab : z ∈ basicOps a b := by
        rcases hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz
        · rw [ops_swap]; exact hz
      cases gs' with
      | nil =>
        change insert z rest = {goal} at tail
        have hzg : z = goal := Finset.mem_singleton.mp (tail ▸ Finset.mem_insert_self z rest)
        have hmem : goal ∈ basicOps a b := hzg ▸ hz_ab
        simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [optimized, Bool.or_eq_true, beq_iff_eq]
        rcases hmem.1 with h1 | h2
        · left; right; exact h1.symm
        · right; exact h2.symm
      | cons g2 gs'' =>
        cases gs'' with
        | cons => simp at hlen
        | nil =>
          have hsub : rest ⊆ {a, b} := by
            intro u hu; rw [hs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
          have hcard2 := chain_card tail
          have hzrest : z ∉ rest := fun hm => hout (hsub hm)
          rw [Finset.card_insert_of_notMem hzrest] at hcard2
          simp only [List.length_singleton] at hcard2
          have hrest1 : rest.card = 1 := by
            by_cases he : rest = ∅
            · subst he
              rcases g2 with ⟨u, v, _⟩
              rcases tail with ⟨hu, hv, huv, _⟩
              simp at hu hv
              exact absurd (hu.trans hv.symm) huv
            · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he); omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
          rw [hw] at tail hsub
          have hw_ab : w = a ∨ w = b := by
            have := hsub (Finset.mem_singleton_self w); simpa using this
          have hzw : z ≠ w := fun heq => hout (heq ▸ hsub (Finset.mem_singleton_self w))
          have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
          have hres := abs_ops hz_ab goal (hw_ab.elim (fun h => .inl (h ▸ hzg)) (fun h => .inr (h ▸ hzg)))
          simp only [optimized, Bool.or_eq_true, beq_iff_eq]
          rcases hres with h1 | h2 | h3 | h4
          · left; left; left; exact h1.symm
          · left; left; right; exact h2.symm
          · left; right; exact h3.symm
          · right; exact h4.symm
  | [a, b, c], hn, _, h =>
    have hnd1 := List.nodup_cons.mp hn
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun heq => hnd1.1 (by simp [heq])
    have hac : a ≠ c := fun heq => hnd1.1 (by simp [heq])
    have hbc : b ≠ c := fun heq => hnd2.1 (by simp [heq])
    have hlen2 : gs.length = 2 := by
      have hc' := chain_card h
      rw [List.toFinset_card_of_nodup hn] at hc'
      simp at hc'; omega
    match gs, hlen2, h with
    | [(x, y, z), g2], _, h =>
      rcases h with ⟨hx, hy, hxy, hz, hout, rest, hs, tail⟩
      have hcard2 := chain_card tail
      have hzrest : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
      rw [Finset.card_insert_of_notMem hzrest] at hcard2
      simp only [List.length_singleton] at hcard2
      have hset3 : ([a, b, c] : List W).toFinset = {a, b, c} := by simp
      rw [hset3] at hs hx hy hout
      have hcard3 : ({a, b, c} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
      have hrest1 : rest.card = 1 := by
        have h1 := Finset.card_insert_le x (insert y rest)
        have h2 := Finset.card_insert_le y rest
        rw [← hs, hcard3] at h1
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest1
      rw [hw] at hs tail
      have hzw : z ≠ w := fun heq => hout (hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (heq ▸ Finset.mem_singleton_self w)))
      have hzg := chain_one_pair (by simpa [insert_empty_eq] using tail) hzw (by simp)
      have htri : (z ∈ basicOps a b ∧ w = c) ∨ (z ∈ basicOps a c ∧ w = b) ∨ (z ∈ basicOps b c ∧ w = a) := by
        have hwx : w ≠ x := by
          intro heq; subst heq
          have : (insert w (insert y ({w} : Finset W))).card ≤ 2 := by
            rw [Finset.insert_comm, show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le y {w}
          rw [← hs, hcard3] at this; omega
        have hwy : w ≠ y := by
          intro heq; subst heq
          have : (insert x (insert w ({w} : Finset W))).card ≤ 2 := by
            rw [show insert w ({w} : Finset W) = {w} by simp]
            exact Finset.card_insert_le x {w}
          rw [← hs, hcard3] at this; omega
        have hwm : w ∈ ({a, b, c} : Finset W) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hwm
        rcases hwm with rfl | rfl | rfl
        · rcases hx with rfl | rfl | rfl
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact absurd rfl hxy
            · exact .inr (.inr ⟨hz, rfl⟩)
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hwy
            · exact .inr (.inr ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact absurd rfl hwy
            · exact .inr (.inl ⟨hz, rfl⟩)
          · exact absurd rfl hwx
          · rcases hy with rfl | rfl | rfl
            · exact .inr (.inl ⟨ops_swap _ _ ▸ hz, rfl⟩)
            · exact absurd rfl hwy
            · exact absurd rfl hxy
        · rcases hx with rfl | rfl | rfl
          · rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · exact .inl ⟨hz, rfl⟩
            · exact absurd rfl hwy
          · rcases hy with rfl | rfl | rfl
            · exact .inl ⟨ops_swap _ _ ▸ hz, rfl⟩
            · exact absurd rfl hxy
            · exact absurd rfl hwy
          · exact absurd rfl hwx
      simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at htri hzg
      simp only [optimized, Bool.or_eq_true, beq_iff_eq]
      rcases htri with ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ | ⟨⟨hz1 | hz1, _⟩, rfl⟩ <;>
        (subst hz1; rcases hzg.1 with hzg | hzg)
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inr hzg.symm)))))
      · exact .inl (.inl (.inl (.inl (.inr hzg.symm))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr hzg.symm))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inr hzg.symm)))
      · exact .inl (.inl (.inr hzg.symm))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (by rw [hzg]; ac_rfl)))))))
      · exact .inl (.inr hzg.symm)
      · exact .inr hzg.symm
      · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr (by rw [hzg]; ac_rfl)))))))
  | _ :: _ :: _ :: _ :: _, _, hc, _ => simp at hc; omega

theorem optimized_complete (n : ℕ) (ws : List W) (extra last : ℕ) (gs : List (W × W × W))
    (hn : ws.Nodup) (hlen : gs.length ≤ n)
    (room : extra + ws.length = n + 1)
    (hord : chainOrd BitVec.toNat last gs)
    (h : liveChain basicOps goal gs ws.toFinset) :
    optimized n extra last ws = true := by
  induction n generalizing ws extra last gs with
  | zero =>
    have hnil : gs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [optimized, singleton_list hn h]
  | succ k ih =>
    cases k with
    | zero => exact optimized_one hn hlen h
    | succ m =>
      cases m with
      | zero => exact optimized_two hn hlen h
      | succ p =>
        cases gs with
        | nil => simp [optimized, singleton_list hn h]
        | cons g gs' =>
          rcases g with ⟨a, b, z⟩
          rcases h with ⟨ha, hb, hab, hz, hout, needed, hs, tail⟩
          rcases hord with ⟨hg_ord, hgs_ord⟩
          obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
          have go {a b : W} (perm : ws.Perm (a :: b :: r))
              (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b)
              (hord' : a.toNat = last ∨ b.toNat = last ∨ last ≤ z.toNat) :
              dispatch extra last (optimized (p + 2)) a b r = true := by
            obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
            have hzws : z ∉ a :: b :: r := fun hu => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hu))
            have hna : z ≠ a := fun h => hzws (h ▸ List.mem_cons_self)
            have hnb : z ≠ b := fun h => hzws (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
            have hnr : z ∉ r := fun h => hzws (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
            have hznew : z ∉ kept := by
              intro hu
              apply hout
              rw [hset]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
            have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
            have hl : liveChain basicOps goal gs' (z :: kept).toFinset := by
              simpa [hfin] using tail
            have hlen' : gs'.length ≤ p + 2 := by simp at hlen; omega
            have hc := chain_card hl
            rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
            have len := perm.length_eq
            simp only [List.length_cons] at len
            apply dispatch_complete (k := p + 2) (extra := extra) (last := last) (optimized (p + 2))
              hop hna hnb hnr hord' hk (by omega) (by omega) (cuts_full hl)
            apply ih _ _ _ gs' hnd hlen' _ hgs_ord hl
            simp; omega
          simp only [optimized, Bool.or_eq_true, List.any_eq_true]
          right
          rcases hm with direct | swap
          · exact ⟨(a, b, r), direct, go hp hs hz hg_ord⟩
          · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm])
              (ops_swap a b ▸ hz) (by rcases hg_ord with h | h | h; exact .inr (.inl h); exact .inl h; exact .inr (.inr h))⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev U := BitVec 136

def A (u : Fin 4) (v : Fin 6) : Bool :=
  (288507 : Nat).testBit (6 * u.val + v.val)

def posL : List (Fin 4 × Fin 4) := [(0, 0), (0, 1), (0, 3), (1, 0), (1, 1), (2, 1), (2, 2), (3, 0)]

def negL : List (Fin 4 × Fin 4) := [(0, 2), (1, 2), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2), (3, 3)]

def minorSample (k : Fin 128) : Fin 4 × Fin 4 :=
  if k.val < 64 then negL.getD (k.val % 8) (0, 0)
  else posL.getD ((k.val - 64) / 8) (0, 0)

def keepColumn (v : Fin 4) : Fin 6 :=
  if v.val = 3 then 5 else ⟨v.val, by omega⟩

def fullSample (k : Fin 136) : Fin 4 × Fin 6 :=
  if h : k.val < 128 then
    let pair := minorSample ⟨k.val, h⟩
    (pair.1, keepColumn pair.2)
  else
    (⟨(k.val - 128) / 2, by have := k.isLt; omega⟩, if k.val % 2 = 0 then 3 else 4)

def extendWord (hi : Nat) (lo : W) : U := BitVec.ofNat 8 hi ++ lo

def fullInputs : List U := [extendWord 3 (word 16777215 72340172838076673), extendWord 12 (word 1099494850560 434041037028460038), extendWord 48 (word 72056494526300160 1736164148113840152), extendWord 192 (word 18374686479671623680 16204198715729174752), extendWord 0 (word 18374686483949814015 578721382704613384), extendWord 0 (word 281470681808640 2314885530818453536), extendWord 0 (word 71776119061217280 4846791580151137091), extendWord 85 (word 0 0), extendWord 170 (word 0 0), extendWord 0 (word 16711680 10706345580035347604)]

def fullGoal : U := extendWord 15 goal

theorem full_input_rows : ∀ k : Fin 136,
    fullInputs.map (fun w => w[k.val]) = oneEach (fullSample k).1 (fullSample k).2 := by
  decide +kernel

theorem full_goal_rows : ∀ k : Fin 136, fullGoal[k.val] = A (fullSample k).1 (fullSample k).2 := by
  decide +kernel

theorem full_rows_eval (C : Circuit) (hr : Represents A C) (k : Fin 136) :
    (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (fullInputs.map (fun w => w[k.val]))).getD C.output false = fullGoal[k.val] := by
  rw [full_input_rows k, full_goal_rows k]
  exact hr (fullSample k).1 (fullSample k).2

def shrink (w : U) : W := w.setWidth 128

def project (s : Finset U) : Finset W :=
  ((s.image shrink).erase 0).erase (BitVec.allOnes 128)

def zeros (s : Finset U) : Nat := (s.filter (fun a => shrink a = 0)).card

theorem project_mono {s t : Finset U} (h : s ⊆ t) : project s ⊆ project t := by
  unfold project
  exact Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.image_subset_image h))

theorem zeros_paid (a b z : U) (r : Finset U) (ha : shrink a ≠ 0) (hb : shrink b ≠ 0) :
    zeros (insert a (insert b r)) ≤ zeros (insert z r) := by
  simp only [zeros, Finset.filter_insert, if_neg ha, if_neg hb]
  split_ifs
  · exact Finset.card_le_card (Finset.subset_insert _ _)
  · exact le_rfl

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

theorem zeros_free (a b z : U) (r : Finset U)
    (hn : z ∉ insert a (insert b r))
    (hz : shrink a = 0 → shrink b = 0 → shrink z = 0) :
    zeros (insert a (insert b r)) ≤ zeros (insert z r) + 1 :=
  filter_card_free (fun w => shrink w = 0) a b z r hn hz

theorem project_subset_insert (a b z : U) (r : Finset U) :
    project (insert z r) ⊆ insert (shrink z) (project (insert a (insert b r))) := by
  intro x hx
  simp only [project, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hx ⊢
  rcases hx with ⟨hxt, hx0, w, (rfl | hw), rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hxt, hx0, w, Or.inr (Or.inr hw), rfl⟩

theorem project_subset_free (a b z : U) (r : Finset U)
    (hz : shrink z = 0 ∨ shrink z = BitVec.allOnes 128 ∨ shrink z = shrink a ∨ shrink z = shrink b) :
    project (insert z r) ⊆ project (insert a (insert b r)) := by
  intro x hx
  simp only [project, Finset.mem_erase, Finset.mem_image, Finset.mem_insert] at hx ⊢
  rcases hx with ⟨hxt, hx0, w, (rfl | hw), rfl⟩
  · rcases hz with hz | hz | hz | hz
    · exact False.elim (hx0 hz)
    · exact False.elim (hxt hz)
    · exact ⟨hxt, hx0, a, Or.inl rfl, hz.symm⟩
    · exact ⟨hxt, hx0, b, Or.inr (Or.inl rfl), hz.symm⟩
  · exact ⟨hxt, hx0, w, Or.inr (Or.inr hw), rfl⟩

theorem shrink_zero (a b z : U) (hz : z ∈ truthSet a b)
    (ha : shrink a = 0) (hb : shrink b = 0) : shrink z = 0 := by
  simp only [truthSet, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz.1 with rfl | rfl <;> simp_all [shrink]

abbrev Free (x y z : W) : Prop :=
  z = 0 ∨ z = BitVec.allOnes 128 ∨ z = x ∨ z = y

theorem shrink_cases (a b z : U) (hz : z ∈ truthSet a b) :
    Free (shrink a) (shrink b) (shrink z) ∨
      ((shrink a ≠ 0 ∧ shrink a ≠ BitVec.allOnes 128) ∧
       (shrink b ≠ 0 ∧ shrink b ≠ BitVec.allOnes 128) ∧
       shrink a ≠ shrink b ∧ shrink z ∈ basicOps (shrink a) (shrink b)) := by
  simp only [truthSet, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  have hw : shrink z = shrink a &&& shrink b ∨ shrink z = shrink a ||| shrink b := by
    rcases hz.1 with rfl | rfl
    · exact Or.inl (BitVec.setWidth_and)
    · exact Or.inr (BitVec.setWidth_or)
  generalize hx_def : shrink a = x at *
  generalize hy_def : shrink b = y at *
  generalize hw_def : shrink z = w at *
  by_cases h : Free x y w
  · exact Or.inl h
  right
  have hx : x ≠ 0 := by
    rintro rfl
    apply h
    rcases hw with hw | hw <;> simp_all [Free]
  have hy : y ≠ 0 := by
    rintro rfl
    apply h
    rcases hw with hw | hw <;> simp_all [Free]
  have hxt : x ≠ BitVec.allOnes 128 := by
    rintro rfl
    apply h
    rcases hw with hw | hw
    · exact Or.inr (Or.inr (Or.inr (hw.trans BitVec.allOnes_and)))
    · exact Or.inr (Or.inl (hw.trans BitVec.allOnes_or))
  have hyt : y ≠ BitVec.allOnes 128 := by
    rintro rfl
    apply h
    rcases hw with hw | hw
    · exact Or.inr (Or.inr (Or.inl (hw.trans BitVec.and_allOnes)))
    · exact Or.inr (Or.inl (hw.trans BitVec.or_allOnes))
  have hxy : x ≠ y := by
    rintro rfl
    apply h
    rcases hw with hw | hw <;> simp_all [Free]
  have hw0 : w ≠ 0 := fun e => h (Or.inl e)
  have hwt : w ≠ BitVec.allOnes 128 := fun e => h (Or.inr (Or.inl e))
  refine ⟨⟨hx, hxt⟩, ⟨hy, hyt⟩, hxy, ?_⟩
  simp only [basicOps, ops, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false, Bool.and_eq_true, bne_iff_ne]
  exact ⟨hw, hw0, hwt⟩

theorem projection {gs : List (U × U × U)} {s : Finset U}
    (h : liveChain truthSet fullGoal gs s) :
    ∃ j, j + zeros s ≤ gs.length ∧ build basicOps goal j (project s) := by
  induction gs generalizing s with
  | nil =>
    change s = {fullGoal} at h
    subst s
    refine ⟨0, by decide +kernel, ?_⟩
    change goal ∈ project {fullGoal}
    decide +kernel
  | cons g gs ih =>
    rcases g with ⟨a, b, z⟩
    rcases h with ⟨_, _, _, hz, hout, r, rfl, tail⟩
    obtain ⟨j, hj, hbuild⟩ := ih tail
    rcases shrink_cases a b z hz with h | ⟨ha, hb, hab', hop⟩
    · have cost := zeros_free a b z r hout (shrink_zero a b z hz)
      exact ⟨j, by simp only [List.length_cons]; omega,
        build_mono (project_subset_free a b z r h) hbuild⟩
    · refine ⟨j + 1, ?_, Or.inr ⟨shrink a, ?_, shrink b, ?_, hab', shrink z, hop,
        build_mono (project_subset_insert a b z r) hbuild⟩⟩
      · have := zeros_paid a b z r ha.1 hb.1
        simp only [List.length_cons]
        omega
      · exact Finset.mem_erase.mpr ⟨ha.2, Finset.mem_erase.mpr ⟨ha.1, Finset.mem_image.mpr ⟨a, by simp, rfl⟩⟩⟩
      · exact Finset.mem_erase.mpr ⟨hb.2, Finset.mem_erase.mpr ⟨hb.1, Finset.mem_image.mpr ⟨b, by simp, rfl⟩⟩⟩

def distinguished (i : Fin 2) : U := fullInputs.getD (7 + i.val) 0

def fullDiffers (i : Fin 2) (w : U) : Prop :=
  w.getLsbD (128 + i.val) = true ∧ w.getLsbD 0 = false

theorem fullDiffers_op (i : Fin 2) (a b z : U) (hz : z ∈ truthSet a b)
    (hd : fullDiffers i z) : fullDiffers i a ∨ fullDiffers i b := by
  simp only [truthSet, truthOps, List.mem_toFinset, List.mem_filter, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  unfold fullDiffers at hd ⊢
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (128 + i.val) <;> cases a.getLsbD 0 <;>
    cases b.getLsbD (128 + i.val) <;> cases b.getLsbD 0 <;> simp

theorem fullDiffers_goal : ∀ i : Fin 2, fullDiffers i fullGoal := by
  unfold fullDiffers
  decide +kernel

theorem fullDiffers_unique : ∀ i : Fin 2,
    fullInputs.all (fun w => decide
      ((w.getLsbD (128 + i.val) = true ∧ w.getLsbD 0 = false) → w = distinguished i)) = true := by
  decide +kernel

theorem two_projected_zeros {gs : List (U × U × U)} {s : Finset U}
    (hs : s ⊆ fullInputs.toFinset) (h : liveChain truthSet fullGoal gs s) :
    2 ≤ zeros s := by
  have force (i : Fin 2) : distinguished i ∈ s := by
    obtain ⟨w, hw, hd⟩ := chain_separates (fullDiffers i) (fullDiffers_goal i) (fullDiffers_op i) h
    have ok := List.all_eq_true.mp (fullDiffers_unique i) w (List.mem_toFinset.mp (hs hw))
    exact (of_decide_eq_true ok hd) ▸ hw
  have subset : {distinguished 0, distinguished 1} ⊆ s.filter (fun w => shrink w = 0) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨force 0, by decide⟩
    · exact Finset.mem_filter.mpr ⟨force 1, by decide⟩
  have hcard := Finset.card_le_card subset
  have card : ({distinguished 0, distinguished 1} : Finset U).card = 2 := by decide
  rw [card] at hcard
  exact hcard


def fromLayer (next : Nat → Nat → List W → Bool) (e last : Nat) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatch e last next a b r)

theorem fromLayer_eq (k : Nat) {next : Nat → Nat → List W → Bool}
    (h : next = optimized (k + 2)) : fromLayer next = optimized (k + 3) := by
  funext e last ws
  simp only [fromLayer, h, optimized]

abbrev Frontier := Nat × Nat × List W

def negativeCheck (run : Nat → Nat → List W → Bool) (entry : Frontier) : Bool :=
  !(run entry.1 entry.2.1 entry.2.2)

theorem cut_eq (run : Nat → Nat → List W → Bool) (done : List Frontier)
    (proof : done.all (negativeCheck run) = true) :
    (fun e last ws => if done.contains (e, last, ws) then false else run e last ws) = run := by
  funext e last ws
  split_ifs with h
  · have mem : (e, last, ws) ∈ done := List.contains_iff_mem.mp h
    have check := List.all_eq_true.mp proof _ mem
    cases val : run e last ws <;> simp_all [negativeCheck]
  · rfl

abbrev w0 : W := (word 0 72340172838076673)
abbrev w1 : W := (word 0 144680345676153346)
abbrev w2 : W := (word 0 289360691352306692)
abbrev w3 : W := (word 0 578721382704613384)
abbrev w4 : W := (word 0 1157442765409226768)
abbrev w5 : W := (word 0 2314885530818453536)
abbrev w6 : W := (word 0 4629771061636907072)
abbrev w7 : W := (word 0 9259542123273814144)
abbrev w8 : W := (word 255 0)
abbrev w9 : W := (word 65280 0)
abbrev w10 : W := (word 16711680 0)
abbrev w11 : W := (word 16711680 289360691352306692)
abbrev w12 : W := (word 16711680 10706345580035347604)
abbrev w13 : W := (word 16776960 0)
abbrev w14 : W := (word 16777215 72340172838076673)
abbrev w15 : W := (word 16777215 10778685752873424277)
abbrev w16 : W := (word 4278190080 0)
abbrev w17 : W := (word 1095216660480 0)
abbrev w18 : W := (word 1099494850560 434041037028460038)
abbrev w19 : W := (word 1099511562240 434041037028460038)
abbrev w20 : W := (word 1099511562240 10851025925711500950)
abbrev w21 : W := (word 1099511627775 506381209866536711)
abbrev w22 : W := (word 1099511627775 10923366098549577623)
abbrev w23 : W := (word 280375465082880 0)
abbrev w24 : W := (word 281470681808640 2314885530818453536)
abbrev w25 : W := (word 281470698520320 2314885530818453536)
abbrev w26 : W := (word 281470698520320 13021231110853801140)
abbrev w27 : W := (word 281470698520575 2387225703656530209)
abbrev w28 : W := (word 281474959998720 2748926567846913574)
abbrev w29 : W := (word 281474976710400 13165911456529954486)
abbrev w30 : W := (word 71776119061217280 0)
abbrev w31 : W := (word 71776119061217280 4846791580151137091)
abbrev w32 : W := (word 71776119077928960 4846791580151137091)
abbrev w33 : W := (word 71776119077928960 10706345580035347604)
abbrev w34 : W := (word 71776119077928960 15553137160186484695)
abbrev w35 : W := (word 71776119077994495 72340172838076673)
abbrev w36 : W := (word 71776119077994495 4846791580151137091)
abbrev w37 : W := (word 71776119077994495 15553137160186484695)
abbrev w38 : W := (word 71777218556067840 434041037028460038)
abbrev w39 : W := (word 71777218556067840 5136152271503443783)
abbrev w40 : W := (word 71777218572779520 15553137160186484695)
abbrev w41 : W := (word 71777218572845055 5136152271503443783)
abbrev w42 : W := (word 72056494526300160 1736164148113840152)
abbrev w43 : W := (word 72056494526300160 6582955728264977243)
abbrev w44 : W := (word 72056494543011840 1736164148113840152)
abbrev w45 : W := (word 72056494543011840 11285066962739960988)
abbrev w46 : W := (word 72056494543011840 16131858542891098079)
abbrev w47 : W := (word 72056494543077375 1808504320951916825)
abbrev w48 : W := (word 72056494543077375 6582955728264977243)
abbrev w49 : W := (word 72056494543077375 11357407135578037661)
abbrev w50 : W := (word 72057589743025920 2314885530818453536)
abbrev w51 : W := (word 72057589743025920 4051049678932293688)
abbrev w52 : W := (word 72057589743025920 7161677110969590627)
abbrev w53 : W := (word 72057589759737600 13599952493558414524)
abbrev w54 : W := (word 72057589759737855 7161677110969590627)
abbrev w55 : W := (word 72057594021150720 2170205185142300190)
abbrev w56 : W := (word 72057594021150720 6872316419617283935)
abbrev w57 : W := (word 72057594021216000 7451037802321897319)
abbrev w58 : W := (word 72057594037862400 11429747308416114334)
abbrev w59 : W := (word 18374686479671623680 0)
abbrev w60 : W := (word 18374686479671623680 16204198715729174752)
abbrev w61 : W := (word 18374686479688335360 10706345580035347604)
abbrev w62 : W := (word 18374686479688335360 16204198715729174752)
abbrev w63 : W := (word 18374686479688335360 17651002172490708212)
abbrev w64 : W := (word 18374686479688400895 72340172838076673)
abbrev w65 : W := (word 18374686479688400895 16276538888567251425)
abbrev w66 : W := (word 18374686483949814015 578721382704613384)
abbrev w67 : W := (word 18374686483949814015 16782920098433788136)
abbrev w68 : W := (word 18374686483966525695 578721382704613384)
abbrev w69 : W := (word 18374686483966525695 11285066962739960988)
abbrev w70 : W := (word 18374686483966590975 651061555542690057)
abbrev w71 : W := (word 18374687579166474240 434041037028460038)
abbrev w72 : W := (word 18374687579166474240 16638239752757634790)
abbrev w73 : W := (word 18374687579166474495 1012762419733073422)
abbrev w74 : W := (word 18374687579183185920 17795682518166861558)
abbrev w75 : W := (word 18374687579183186175 11429747308416114334)
abbrev w76 : W := (word 18374687579183251455 16710579925595711463)
abbrev w77 : W := (word 18374967950353432320 2314885530818453536)
abbrev w78 : W := (word 18374967950353432320 16204198715729174752)
abbrev w79 : W := (word 18374967950370144000 17651002172490708212)
abbrev w80 : W := (word 18374967950370144255 16276538888567251425)
abbrev w81 : W := (word 18374967954631622400 16638239752757634790)
abbrev w82 : W := (word 18374967954631622655 2893606913523066920)
abbrev w83 : W := (word 18374967954631622655 16782920098433788136)
abbrev w84 : W := (word 18374967954648334335 13599952493558414524)
abbrev w85 : W := (word 18446462598732840960 4846791580151137091)
abbrev w86 : W := (word 18446462598732840960 16204198715729174752)
abbrev w87 : W := (word 18446462598732840960 16421219234243404771)
abbrev w88 : W := (word 18446462598749618175 16421219234243404771)
abbrev w89 : W := (word 18446462603011031295 578721382704613384)
abbrev w90 : W := (word 18446462603011031295 5425512962855750475)
abbrev w91 : W := (word 18446462603027808255 5425512962855750475)
abbrev w92 : W := (word 18446463698227691520 16710579925595711463)
abbrev w93 : W := (word 18446463698227691775 5714873654208057167)
abbrev w94 : W := (word 18446742974197923840 1736164148113840152)
abbrev w95 : W := (word 18446742974197923840 17940362863843014904)
abbrev w96 : W := (word 18446742974214635520 18229723555195321596)
abbrev w97 : W := (word 18446742978476114175 1736164148113840152)
abbrev w98 : W := (word 18446742978476114175 6582955728264977243)
abbrev w99 : W := (word 18446742978476114175 17940362863843014904)
abbrev w100 : W := (word 18446742978492825855 11285066962739960988)
abbrev w101 : W := (word 18446742978492891135 1808504320951916825)
abbrev w102 : W := (word 18446744069414649600 16421219234243404771)
abbrev w103 : W := (word 18446744069414649600 17940362863843014904)
abbrev w104 : W := (word 18446744073692774655 2170205185142300190)
abbrev w105 : W := (word 18446744073692839935 4051049678932293688)

def run6 := optimized 6
theorem run6_eq : run6 = optimized 6 := rfl

def tab6_0 : List Frontier :=
  [(0, w19.toNat, [w19, w10, w36, w42, w60, w66, w24]),
   (1, w44.toNat, [w44, w36, w18, w60, w66, w24]),
   (0, w44.toNat, [w44, w10, w36, w18, w60, w66, w24]),
   (0, w44.toNat, [w44, w42, w36, w18, w60, w66, w24]),
   (0, w62.toNat, [w62, w10, w36, w18, w42, w66, w24]),
   (1, w68.toNat, [w68, w36, w18, w42, w60, w24]),
   (0, w68.toNat, [w68, w10, w36, w18, w42, w60, w24]),
   (0, w68.toNat, [w68, w66, w36, w18, w42, w60, w24]),
   (1, w25.toNat, [w25, w36, w18, w42, w60, w66]),
   (0, w25.toNat, [w25, w10, w36, w18, w42, w60, w66]),
   (0, w25.toNat, [w25, w24, w36, w18, w42, w60, w66]),
   (1, w41.toNat, [w41, w10, w42, w60, w66, w24]),
   (0, w41.toNat, [w41, w36, w10, w42, w60, w66, w24]),
   (0, w41.toNat, [w41, w18, w10, w42, w60, w66, w24]),
   (0, w88.toNat, [w88, w36, w10, w18, w42, w66, w24]),
   (0, w72.toNat, [w72, w18, w10, w36, w42, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked6_0 : tab6_0.all (negativeCheck run6) = true := by
  decide +kernel

def tab6_1 : List Frontier :=
  [(1, w97.toNat, [w97, w10, w36, w18, w60, w24]),
   (0, w97.toNat, [w97, w42, w10, w36, w18, w60, w24]),
   (0, w97.toNat, [w97, w66, w10, w36, w18, w60, w24]),
   (0, w59.toNat, [w59, w66, w10, w36, w18, w42, w24]),
   (0, w78.toNat, [w78, w24, w10, w36, w18, w42, w66]),
   (0, w76.toNat, [w76, w21, w10, w42, w66, w24, w31]),
   (0, w41.toNat, [w41, w21, w10, w42, w60, w66, w24]),
   (0, w41.toNat, [w41, w31, w10, w42, w60, w66, w24]),
   (1, w44.toNat, [w44, w21, w60, w66, w24, w31]),
   (0, w44.toNat, [w44, w10, w21, w60, w66, w24, w31]),
   (0, w44.toNat, [w44, w42, w21, w60, w66, w24, w31]),
   (1, w62.toNat, [w62, w21, w42, w66, w24, w31]),
   (0, w62.toNat, [w62, w10, w21, w42, w66, w24, w31]),
   (0, w62.toNat, [w62, w60, w21, w42, w66, w24, w31]),
   (1, w68.toNat, [w68, w21, w42, w60, w24, w31]),
   (0, w68.toNat, [w68, w10, w21, w42, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked6_1 : tab6_1.all (negativeCheck run6) = true := by
  decide +kernel

def tab6_2 : List Frontier :=
  [(0, w68.toNat, [w68, w66, w21, w42, w60, w24, w31]),
   (1, w25.toNat, [w25, w21, w42, w60, w66, w31]),
   (0, w25.toNat, [w25, w10, w21, w42, w60, w66, w31]),
   (0, w25.toNat, [w25, w24, w21, w42, w60, w66, w31]),
   (0, w32.toNat, [w32, w10, w21, w42, w60, w66, w24]),
   (1, w97.toNat, [w97, w21, w10, w60, w24, w31]),
   (0, w97.toNat, [w97, w42, w21, w10, w60, w24, w31]),
   (0, w97.toNat, [w97, w66, w21, w10, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked6_2 : tab6_2.all (negativeCheck run6) = true := by
  decide +kernel

def tab6_3 : List Frontier :=
  [(0, w30.toNat, [w30, w42, w21, w10, w60, w66, w24]),
   (0, w59.toNat, [w59, w66, w21, w10, w42, w24, w31]),
   (1, w78.toNat, [w78, w21, w10, w42, w66, w31]),
   (0, w78.toNat, [w78, w60, w21, w10, w42, w66, w31]),
   (0, w78.toNat, [w78, w24, w21, w10, w42, w66, w31]),
   (1, w87.toNat, [w87, w21, w10, w42, w66, w24]),
   (0, w87.toNat, [w87, w60, w21, w10, w42, w66, w24]),
   (0, w87.toNat, [w87, w31, w21, w10, w42, w66, w24]),
   (0, w52.toNat, [w52, w24, w21, w10, w42, w60, w66])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked6_3 : tab6_3.all (negativeCheck run6) = true := by
  decide +kernel

def table6 : List Frontier :=
  tab6_0 ++ tab6_1 ++ tab6_2 ++ tab6_3

theorem checkedTable6 : table6.all (negativeCheck run6) = true := by
  simp only [table6, List.all_append, checked6_0, checked6_1, checked6_2, checked6_3, Bool.and_self]

def cut6 (e last : Nat) (ws : List W) : Bool :=
  if table6.contains (e, last, ws) then false else run6 e last ws

theorem cut6_eq : cut6 = optimized 6 :=
  (cut_eq run6 table6 checkedTable6).trans run6_eq

def run7 := fromLayer cut6
theorem run7_eq : run7 = optimized 7 := fromLayer_eq 4 cut6_eq

def tab7_0 : List Frontier :=
  [(0, w76.toNat, [w76, w21, w14, w42, w66, w24, w31, w12]),
   (1, w41.toNat, [w41, w14, w42, w60, w66, w24, w12]),
   (0, w41.toNat, [w41, w21, w14, w42, w60, w66, w24, w12]),
   (0, w41.toNat, [w41, w31, w14, w42, w60, w66, w24, w12]),
   (0, w11.toNat, [w11, w21, w14, w42, w60, w66, w24, w31]),
   (0, w22.toNat, [w22, w12, w14, w42, w60, w66, w24, w31]),
   (0, w47.toNat, [w47, w42, w21, w60, w66, w24, w31, w12]),
   (1, w65.toNat, [w65, w21, w42, w66, w24, w31, w12]),
   (0, w65.toNat, [w65, w14, w21, w42, w66, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_0 : tab7_0.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_1 : List Frontier :=
  [(0, w65.toNat, [w65, w60, w21, w42, w66, w24, w31, w12]),
   (0, w70.toNat, [w70, w66, w21, w42, w60, w24, w31, w12]),
   (0, w27.toNat, [w27, w24, w21, w42, w60, w66, w31, w12]),
   (1, w36.toNat, [w36, w21, w42, w60, w66, w24, w12]),
   (0, w36.toNat, [w36, w14, w21, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_1 : tab7_1.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_2 : List Frontier :=
  [(0, w36.toNat, [w36, w31, w21, w42, w60, w66, w24, w12]),
   (1, w97.toNat, [w97, w21, w14, w60, w24, w31, w12]),
   (0, w97.toNat, [w97, w42, w21, w14, w60, w24, w31, w12]),
   (0, w97.toNat, [w97, w66, w21, w14, w60, w24, w31, w12]),
   (0, w30.toNat, [w30, w42, w21, w14, w60, w66, w24, w12]),
   (1, w45.toNat, [w45, w21, w14, w60, w66, w24, w31]),
   (0, w45.toNat, [w45, w42, w21, w14, w60, w66, w24, w31]),
   (0, w45.toNat, [w45, w12, w21, w14, w60, w66, w24, w31]),
   (0, w59.toNat, [w59, w66, w21, w14, w42, w24, w31, w12]),
   (1, w78.toNat, [w78, w21, w14, w42, w66, w31, w12]),
   (0, w78.toNat, [w78, w60, w21, w14, w42, w66, w31, w12]),
   (0, w78.toNat, [w78, w24, w21, w14, w42, w66, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_2 : tab7_2.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_3 : List Frontier :=
  [(1, w87.toNat, [w87, w21, w14, w42, w66, w24, w12]),
   (0, w87.toNat, [w87, w60, w21, w14, w42, w66, w24, w12]),
   (0, w87.toNat, [w87, w31, w21, w14, w42, w66, w24, w12]),
   (1, w63.toNat, [w63, w21, w14, w42, w66, w24, w31]),
   (0, w63.toNat, [w63, w60, w21, w14, w42, w66, w24, w31]),
   (0, w63.toNat, [w63, w12, w21, w14, w42, w66, w24, w31]),
   (0, w69.toNat, [w69, w66, w21, w14, w42, w60, w24, w31]),
   (0, w52.toNat, [w52, w24, w21, w14, w42, w60, w66, w12]),
   (0, w26.toNat, [w26, w24, w21, w14, w42, w60, w66, w31]),
   (0, w1.toNat, [w1, w36, w18, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_3 : tab7_3.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_4 : List Frontier :=
  [(1, w41.toNat, [w41, w36, w42, w60, w66, w24, w12]),
   (0, w41.toNat, [w41, w36, w18, w42, w60, w66, w24, w12]),
   (0, w30.toNat, [w30, w36, w42, w18, w60, w66, w24, w12]),
   (0, w48.toNat, [w48, w36, w42, w18, w60, w66, w24, w12]),
   (0, w6.toNat, [w6, w36, w60, w18, w42, w66, w24, w12]),
   (1, w88.toNat, [w88, w36, w18, w42, w66, w24, w12]),
   (0, w88.toNat, [w88, w36, w60, w18, w42, w66, w24, w12]),
   (0, w8.toNat, [w8, w36, w66, w18, w42, w60, w24, w12]),
   (0, w91.toNat, [w91, w36, w66, w18, w42, w60, w24, w12]),
   (0, w9.toNat, [w9, w36, w24, w18, w42, w60, w66, w12]),
   (0, w54.toNat, [w54, w36, w24, w18, w42, w60, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_4 : tab7_4.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_5 : List Frontier :=
  [(1, w10.toNat, [w10, w36, w18, w42, w60, w66, w24]),
   (0, w10.toNat, [w10, w36, w12, w18, w42, w60, w66, w24]),
   (0, w37.toNat, [w37, w36, w12, w18, w42, w60, w66, w24]),
   (0, w55.toNat, [w55, w18, w42, w36, w60, w66, w24, w12]),
   (1, w72.toNat, [w72, w18, w36, w42, w66, w24, w12]),
   (0, w72.toNat, [w72, w18, w60, w36, w42, w66, w24, w12]),
   (0, w73.toNat, [w73, w18, w66, w36, w42, w60, w24, w12]),
   (0, w95.toNat, [w95, w42, w60, w36, w18, w66, w24, w12]),
   (2, w97.toNat, [w97, w36, w18, w60, w24, w12]),
   (1, w97.toNat, [w97, w42, w36, w18, w60, w24, w12]),
   (1, w97.toNat, [w97, w66, w36, w18, w60, w24, w12]),
   (0, w97.toNat, [w97, w42, w66, w36, w18, w60, w24, w12]),
   (0, w51.toNat, [w51, w42, w24, w36, w18, w60, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_5 : tab7_5.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_6 : List Frontier :=
  [(2, w45.toNat, [w45, w36, w18, w60, w66, w24]),
   (1, w45.toNat, [w45, w42, w36, w18, w60, w66, w24]),
   (1, w45.toNat, [w45, w12, w36, w18, w60, w66, w24]),
   (0, w45.toNat, [w45, w42, w12, w36, w18, w60, w66, w24]),
   (1, w59.toNat, [w59, w66, w36, w18, w42, w24, w12]),
   (0, w59.toNat, [w59, w60, w66, w36, w18, w42, w24, w12]),
   (0, w67.toNat, [w67, w60, w66, w36, w18, w42, w24, w12]),
   (1, w78.toNat, [w78, w24, w36, w18, w42, w66, w12]),
   (0, w78.toNat, [w78, w60, w24, w36, w18, w42, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_6 : tab7_6.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_7 : List Frontier :=
  [(1, w63.toNat, [w63, w12, w36, w18, w42, w66, w24]),
   (0, w63.toNat, [w63, w60, w12, w36, w18, w42, w66, w24]),
   (0, w82.toNat, [w82, w66, w24, w36, w18, w42, w60, w12]),
   (1, w69.toNat, [w69, w66, w36, w18, w42, w60, w24]),
   (0, w69.toNat, [w69, w66, w12, w36, w18, w42, w60, w24]),
   (0, w41.toNat, [w41, w36, w14, w42, w60, w66, w24, w12]),
   (0, w41.toNat, [w41, w18, w14, w42, w60, w66, w24, w12]),
   (0, w30.toNat, [w30, w42, w14, w18, w60, w66, w24, w12]),
   (1, w88.toNat, [w88, w14, w18, w42, w66, w24, w12]),
   (0, w88.toNat, [w88, w36, w14, w18, w42, w66, w24, w12]),
   (0, w88.toNat, [w88, w60, w14, w18, w42, w66, w24, w12]),
   (0, w54.toNat, [w54, w24, w14, w18, w42, w60, w66, w12]),
   (0, w10.toNat, [w10, w36, w14, w18, w42, w60, w66, w24]),
   (0, w47.toNat, [w47, w42, w36, w18, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_7 : tab7_7.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_8 : List Frontier :=
  [(1, w65.toNat, [w65, w36, w18, w42, w66, w24, w12]),
   (0, w65.toNat, [w65, w14, w36, w18, w42, w66, w24, w12]),
   (0, w65.toNat, [w65, w60, w36, w18, w42, w66, w24, w12]),
   (0, w70.toNat, [w70, w66, w36, w18, w42, w60, w24, w12]),
   (0, w72.toNat, [w72, w18, w36, w14, w42, w66, w24, w12]),
   (1, w97.toNat, [w97, w36, w14, w18, w60, w24, w12]),
   (0, w97.toNat, [w97, w42, w36, w14, w18, w60, w24, w12]),
   (0, w97.toNat, [w97, w66, w36, w14, w18, w60, w24, w12]),
   (1, w45.toNat, [w45, w36, w14, w18, w60, w66, w24]),
   (0, w45.toNat, [w45, w42, w36, w14, w18, w60, w66, w24]),
   (0, w45.toNat, [w45, w12, w36, w14, w18, w60, w66, w24]),
   (0, w59.toNat, [w59, w66, w36, w14, w18, w42, w24, w12]),
   (1, w78.toNat, [w78, w36, w14, w18, w42, w66, w12]),
   (0, w78.toNat, [w78, w60, w36, w14, w18, w42, w66, w12]),
   (0, w78.toNat, [w78, w24, w36, w14, w18, w42, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_8 : tab7_8.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_9 : List Frontier :=
  [(1, w63.toNat, [w63, w36, w14, w18, w42, w66, w24]),
   (0, w63.toNat, [w63, w60, w36, w14, w18, w42, w66, w24]),
   (0, w63.toNat, [w63, w12, w36, w14, w18, w42, w66, w24]),
   (0, w69.toNat, [w69, w66, w36, w14, w18, w42, w60, w24]),
   (1, w19.toNat, [w19, w14, w42, w60, w66, w24, w31]),
   (0, w19.toNat, [w19, w10, w14, w42, w60, w66, w24, w31]),
   (0, w19.toNat, [w19, w18, w14, w42, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_9 : tab7_9.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_10 : List Frontier :=
  [(1, w44.toNat, [w44, w14, w18, w60, w66, w24, w31]),
   (0, w44.toNat, [w44, w10, w14, w18, w60, w66, w24, w31]),
   (0, w44.toNat, [w44, w42, w14, w18, w60, w66, w24, w31]),
   (1, w62.toNat, [w62, w14, w18, w42, w66, w24, w31]),
   (0, w62.toNat, [w62, w10, w14, w18, w42, w66, w24, w31]),
   (0, w62.toNat, [w62, w60, w14, w18, w42, w66, w24, w31]),
   (1, w68.toNat, [w68, w14, w18, w42, w60, w24, w31]),
   (0, w68.toNat, [w68, w10, w14, w18, w42, w60, w24, w31]),
   (0, w68.toNat, [w68, w66, w14, w18, w42, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_10 : tab7_10.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_11 : List Frontier :=
  [(1, w25.toNat, [w25, w14, w18, w42, w60, w66, w31]),
   (0, w25.toNat, [w25, w10, w14, w18, w42, w60, w66, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_11 : tab7_11.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_12 : List Frontier :=
  [(0, w25.toNat, [w25, w24, w14, w18, w42, w60, w66, w31]),
   (0, w32.toNat, [w32, w10, w14, w18, w42, w60, w66, w24]),
   (1, w21.toNat, [w21, w10, w42, w60, w66, w24, w31]),
   (0, w21.toNat, [w21, w14, w10, w42, w60, w66, w24, w31]),
   (0, w21.toNat, [w21, w18, w10, w42, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_12 : tab7_12.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_13 : List Frontier :=
  [(0, w65.toNat, [w65, w14, w10, w18, w42, w66, w24, w31]),
   (1, w36.toNat, [w36, w10, w18, w42, w60, w66, w24]),
   (0, w36.toNat, [w36, w14, w10, w18, w42, w60, w66, w24]),
   (0, w36.toNat, [w36, w31, w10, w18, w42, w60, w66, w24]),
   (0, w72.toNat, [w72, w18, w10, w14, w42, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_13 : tab7_13.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_14 : List Frontier :=
  [(1, w39.toNat, [w39, w10, w14, w42, w60, w66, w24]),
   (0, w39.toNat, [w39, w18, w10, w14, w42, w60, w66, w24]),
   (0, w39.toNat, [w39, w31, w10, w14, w42, w60, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_14 : tab7_14.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_15 : List Frontier :=
  [(1, w97.toNat, [w97, w10, w14, w18, w60, w24, w31]),
   (0, w97.toNat, [w97, w42, w10, w14, w18, w60, w24, w31]),
   (0, w97.toNat, [w97, w66, w10, w14, w18, w60, w24, w31]),
   (0, w30.toNat, [w30, w42, w10, w14, w18, w60, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_15 : tab7_15.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_16 : List Frontier :=
  [(0, w59.toNat, [w59, w66, w10, w14, w18, w42, w24, w31]),
   (1, w78.toNat, [w78, w10, w14, w18, w42, w66, w31]),
   (0, w78.toNat, [w78, w60, w10, w14, w18, w42, w66, w31]),
   (0, w78.toNat, [w78, w24, w10, w14, w18, w42, w66, w31]),
   (1, w87.toNat, [w87, w10, w14, w18, w42, w66, w24]),
   (0, w87.toNat, [w87, w60, w10, w14, w18, w42, w66, w24]),
   (0, w87.toNat, [w87, w31, w10, w14, w18, w42, w66, w24]),
   (0, w52.toNat, [w52, w24, w10, w14, w18, w42, w60, w66]),
   (0, w0.toNat, [w0, w39, w14, w42, w60, w66, w24, w12]),
   (0, w41.toNat, [w41, w39, w14, w42, w60, w66, w24, w12]),
   (0, w30.toNat, [w30, w39, w42, w14, w60, w66, w24, w12]),
   (0, w56.toNat, [w56, w39, w42, w14, w60, w66, w24, w12]),
   (0, w6.toNat, [w6, w39, w60, w14, w42, w66, w24, w12]),
   (1, w92.toNat, [w92, w39, w14, w42, w66, w24, w12]),
   (0, w92.toNat, [w92, w39, w60, w14, w42, w66, w24, w12]),
   (0, w16.toNat, [w16, w39, w66, w14, w42, w60, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_16 : tab7_16.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_17 : List Frontier :=
  [(0, w93.toNat, [w93, w39, w66, w14, w42, w60, w24, w12]),
   (0, w17.toNat, [w17, w39, w24, w14, w42, w60, w66, w12]),
   (0, w57.toNat, [w57, w39, w24, w14, w42, w60, w66, w12]),
   (0, w2.toNat, [w2, w39, w12, w14, w42, w60, w66, w24]),
   (0, w40.toNat, [w40, w39, w12, w14, w42, w60, w66, w24]),
   (0, w47.toNat, [w47, w14, w42, w39, w60, w66, w24, w12]),
   (1, w65.toNat, [w65, w14, w39, w42, w66, w24, w12]),
   (0, w65.toNat, [w65, w14, w60, w39, w42, w66, w24, w12]),
   (0, w70.toNat, [w70, w14, w66, w39, w42, w60, w24, w12]),
   (0, w95.toNat, [w95, w42, w60, w39, w14, w66, w24, w12]),
   (2, w97.toNat, [w97, w39, w14, w60, w24, w12]),
   (1, w97.toNat, [w97, w42, w39, w14, w60, w24, w12]),
   (1, w97.toNat, [w97, w66, w39, w14, w60, w24, w12]),
   (0, w97.toNat, [w97, w42, w66, w39, w14, w60, w24, w12]),
   (0, w51.toNat, [w51, w42, w24, w39, w14, w60, w66, w12]),
   (1, w45.toNat, [w45, w42, w39, w14, w60, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_17 : tab7_17.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_18 : List Frontier :=
  [(0, w45.toNat, [w45, w42, w12, w39, w14, w60, w66, w24]),
   (1, w59.toNat, [w59, w66, w39, w14, w42, w24, w12]),
   (0, w59.toNat, [w59, w60, w66, w39, w14, w42, w24, w12]),
   (0, w67.toNat, [w67, w60, w66, w39, w14, w42, w24, w12]),
   (1, w78.toNat, [w78, w24, w39, w14, w42, w66, w12]),
   (0, w78.toNat, [w78, w60, w24, w39, w14, w42, w66, w12]),
   (2, w63.toNat, [w63, w39, w14, w42, w66, w24]),
   (1, w63.toNat, [w63, w60, w39, w14, w42, w66, w24]),
   (1, w63.toNat, [w63, w12, w39, w14, w42, w66, w24]),
   (0, w63.toNat, [w63, w60, w12, w39, w14, w42, w66, w24]),
   (0, w82.toNat, [w82, w66, w24, w39, w14, w42, w60, w12]),
   (1, w69.toNat, [w69, w66, w39, w14, w42, w60, w24]),
   (0, w69.toNat, [w69, w66, w12, w39, w14, w42, w60, w24]),
   (0, w10.toNat, [w10, w20, w14, w42, w60, w66, w24, w31]),
   (0, w22.toNat, [w22, w20, w14, w42, w60, w66, w24, w31]),
   (0, w4.toNat, [w4, w20, w42, w14, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_18 : tab7_18.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_19 : List Frontier :=
  [(0, w58.toNat, [w58, w20, w42, w14, w60, w66, w24, w31]),
   (0, w7.toNat, [w7, w20, w60, w14, w42, w66, w24, w31]),
   (1, w74.toNat, [w74, w20, w14, w42, w66, w24, w31]),
   (0, w74.toNat, [w74, w20, w60, w14, w42, w66, w24, w31]),
   (0, w16.toNat, [w16, w20, w66, w14, w42, w60, w24, w31]),
   (0, w75.toNat, [w75, w20, w66, w14, w42, w60, w24, w31]),
   (0, w17.toNat, [w17, w20, w24, w14, w42, w60, w66, w31]),
   (0, w29.toNat, [w29, w20, w24, w14, w42, w60, w66, w31]),
   (0, w1.toNat, [w1, w20, w31, w14, w42, w60, w66, w24]),
   (0, w40.toNat, [w40, w20, w31, w14, w42, w60, w66, w24]),
   (0, w47.toNat, [w47, w14, w42, w20, w60, w66, w24, w31]),
   (1, w65.toNat, [w65, w14, w20, w42, w66, w24, w31]),
   (0, w65.toNat, [w65, w14, w60, w20, w42, w66, w24, w31]),
   (0, w70.toNat, [w70, w14, w66, w20, w42, w60, w24, w31]),
   (0, w27.toNat, [w27, w14, w24, w20, w42, w60, w66, w31]),
   (1, w36.toNat, [w36, w14, w20, w42, w60, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_19 : tab7_19.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_20 : List Frontier :=
  [(0, w36.toNat, [w36, w14, w31, w20, w42, w60, w66, w24]),
   (0, w95.toNat, [w95, w42, w60, w20, w14, w66, w24, w31]),
   (1, w97.toNat, [w97, w66, w20, w14, w60, w24, w31]),
   (0, w97.toNat, [w97, w42, w66, w20, w14, w60, w24, w31]),
   (0, w23.toNat, [w23, w42, w24, w20, w14, w60, w66, w31]),
   (0, w51.toNat, [w51, w42, w24, w20, w14, w60, w66, w31]),
   (1, w30.toNat, [w30, w42, w20, w14, w60, w66, w24]),
   (0, w30.toNat, [w30, w42, w31, w20, w14, w60, w66, w24]),
   (0, w43.toNat, [w43, w42, w31, w20, w14, w60, w66, w24]),
   (1, w59.toNat, [w59, w66, w20, w14, w42, w24, w31]),
   (0, w59.toNat, [w59, w60, w66, w20, w14, w42, w24, w31]),
   (0, w67.toNat, [w67, w60, w66, w20, w14, w42, w24, w31]),
   (1, w78.toNat, [w78, w24, w20, w14, w42, w66, w31]),
   (0, w78.toNat, [w78, w60, w24, w20, w14, w42, w66, w31]),
   (2, w87.toNat, [w87, w20, w14, w42, w66, w24]),
   (1, w87.toNat, [w87, w60, w20, w14, w42, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_20 : tab7_20.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_21 : List Frontier :=
  [(1, w87.toNat, [w87, w31, w20, w14, w42, w66, w24]),
   (0, w87.toNat, [w87, w60, w31, w20, w14, w42, w66, w24]),
   (0, w82.toNat, [w82, w66, w24, w20, w14, w42, w60, w31]),
   (0, w90.toNat, [w90, w66, w31, w20, w14, w42, w60, w24]),
   (1, w52.toNat, [w52, w24, w20, w14, w42, w60, w66]),
   (0, w52.toNat, [w52, w24, w31, w20, w14, w42, w60, w66]),
   (0, w10.toNat, [w10, w14, w18, w42, w60, w66, w24, w31]),
   (0, w58.toNat, [w58, w42, w18, w14, w60, w66, w24, w31]),
   (1, w74.toNat, [w74, w18, w14, w42, w66, w24, w31]),
   (0, w74.toNat, [w74, w20, w18, w14, w42, w66, w24, w31]),
   (0, w74.toNat, [w74, w60, w18, w14, w42, w66, w24, w31]),
   (0, w75.toNat, [w75, w66, w18, w14, w42, w60, w24, w31]),
   (0, w29.toNat, [w29, w24, w18, w14, w42, w60, w66, w31]),
   (0, w21.toNat, [w21, w14, w20, w42, w60, w66, w24, w31]),
   (0, w55.toNat, [w55, w42, w20, w14, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_21 : tab7_21.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_22 : List Frontier :=
  [(1, w72.toNat, [w72, w20, w14, w42, w66, w24, w31]),
   (0, w72.toNat, [w72, w18, w20, w14, w42, w66, w24, w31]),
   (0, w72.toNat, [w72, w60, w20, w14, w42, w66, w24, w31]),
   (0, w73.toNat, [w73, w66, w20, w14, w42, w60, w24, w31]),
   (0, w28.toNat, [w28, w24, w20, w14, w42, w60, w66, w31]),
   (1, w39.toNat, [w39, w20, w14, w42, w60, w66, w24]),
   (0, w39.toNat, [w39, w18, w20, w14, w42, w60, w66, w24]),
   (0, w39.toNat, [w39, w31, w20, w14, w42, w60, w66, w24]),
   (0, w65.toNat, [w65, w14, w20, w18, w42, w66, w24, w31]),
   (0, w36.toNat, [w36, w14, w20, w18, w42, w60, w66, w24]),
   (1, w97.toNat, [w97, w20, w18, w14, w60, w24, w31]),
   (0, w97.toNat, [w97, w42, w20, w18, w14, w60, w24, w31]),
   (0, w97.toNat, [w97, w66, w20, w18, w14, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_22 : tab7_22.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_23 : List Frontier :=
  [(0, w30.toNat, [w30, w42, w20, w18, w14, w60, w66, w24]),
   (0, w59.toNat, [w59, w66, w20, w18, w14, w42, w24, w31]),
   (1, w78.toNat, [w78, w20, w18, w14, w42, w66, w31]),
   (0, w78.toNat, [w78, w60, w20, w18, w14, w42, w66, w31]),
   (0, w78.toNat, [w78, w24, w20, w18, w14, w42, w66, w31]),
   (1, w87.toNat, [w87, w20, w18, w14, w42, w66, w24]),
   (0, w87.toNat, [w87, w60, w20, w18, w14, w42, w66, w24]),
   (0, w87.toNat, [w87, w31, w20, w18, w14, w42, w66, w24]),
   (0, w52.toNat, [w52, w24, w20, w18, w14, w42, w60, w66]),
   (0, w8.toNat, [w8, w97, w14, w18, w60, w24, w31, w12]),
   (0, w101.toNat, [w101, w97, w14, w18, w60, w24, w31, w12]),
   (0, w16.toNat, [w16, w97, w18, w14, w60, w24, w31, w12]),
   (0, w104.toNat, [w104, w97, w18, w14, w60, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_23 : tab7_23.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_24 : List Frontier :=
  [(1, w59.toNat, [w59, w97, w14, w18, w24, w31, w12]),
   (0, w59.toNat, [w59, w97, w60, w14, w18, w24, w31, w12]),
   (0, w99.toNat, [w99, w97, w60, w14, w18, w24, w31, w12]),
   (0, w23.toNat, [w23, w97, w24, w14, w18, w60, w31, w12]),
   (0, w105.toNat, [w105, w97, w24, w14, w18, w60, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_24 : tab7_24.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_25 : List Frontier :=
  [(1, w30.toNat, [w30, w97, w14, w18, w60, w24, w12]),
   (0, w30.toNat, [w30, w97, w31, w14, w18, w60, w24, w12]),
   (0, w98.toNat, [w98, w97, w31, w14, w18, w60, w24, w12]),
   (0, w4.toNat, [w4, w97, w12, w14, w18, w60, w24, w31]),
   (1, w100.toNat, [w100, w97, w14, w18, w60, w24, w31]),
   (0, w100.toNat, [w100, w97, w12, w14, w18, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_25 : tab7_25.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_26 : List Frontier :=
  [(1, w35.toNat, [w35, w42, w18, w60, w66, w24, w12]),
   (0, w35.toNat, [w35, w30, w42, w18, w60, w66, w24, w12]),
   (0, w35.toNat, [w35, w14, w42, w18, w60, w66, w24, w12]),
   (1, w38.toNat, [w38, w42, w14, w60, w66, w24, w12]),
   (0, w38.toNat, [w38, w30, w42, w14, w60, w66, w24, w12]),
   (0, w38.toNat, [w38, w18, w42, w14, w60, w66, w24, w12]),
   (1, w86.toNat, [w86, w42, w14, w18, w66, w24, w12]),
   (0, w86.toNat, [w86, w30, w42, w14, w18, w66, w24, w12]),
   (0, w86.toNat, [w86, w60, w42, w14, w18, w66, w24, w12]),
   (0, w89.toNat, [w89, w30, w42, w14, w18, w60, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_26 : tab7_26.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_27 : List Frontier :=
  [(1, w50.toNat, [w50, w42, w14, w18, w60, w66, w12]),
   (0, w50.toNat, [w50, w30, w42, w14, w18, w60, w66, w12]),
   (0, w50.toNat, [w50, w24, w42, w14, w18, w60, w66, w12]),
   (0, w33.toNat, [w33, w30, w42, w14, w18, w60, w66, w24]),
   (0, w47.toNat, [w47, w14, w30, w18, w60, w66, w24, w12]),
   (0, w55.toNat, [w55, w18, w30, w14, w60, w66, w24, w12]),
   (1, w97.toNat, [w97, w30, w14, w18, w60, w24, w12]),
   (0, w97.toNat, [w97, w42, w30, w14, w18, w60, w24, w12]),
   (0, w97.toNat, [w97, w66, w30, w14, w18, w60, w24, w12]),
   (1, w45.toNat, [w45, w30, w14, w18, w60, w66, w24]),
   (0, w45.toNat, [w45, w42, w30, w14, w18, w60, w66, w24]),
   (0, w45.toNat, [w45, w12, w30, w14, w18, w60, w66, w24]),
   (0, w65.toNat, [w65, w14, w30, w42, w18, w66, w24, w12]),
   (0, w72.toNat, [w72, w18, w30, w42, w14, w66, w24, w12]),
   (0, w59.toNat, [w59, w66, w30, w42, w14, w18, w24, w12]),
   (1, w78.toNat, [w78, w30, w42, w14, w18, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_27 : tab7_27.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_28 : List Frontier :=
  [(0, w78.toNat, [w78, w60, w30, w42, w14, w18, w66, w12]),
   (0, w78.toNat, [w78, w24, w30, w42, w14, w18, w66, w12]),
   (1, w63.toNat, [w63, w30, w42, w14, w18, w66, w24]),
   (0, w63.toNat, [w63, w60, w30, w42, w14, w18, w66, w24]),
   (0, w63.toNat, [w63, w12, w30, w42, w14, w18, w66, w24]),
   (0, w69.toNat, [w69, w66, w30, w42, w14, w18, w60, w24]),
   (0, w10.toNat, [w10, w45, w14, w18, w60, w66, w24, w31]),
   (0, w49.toNat, [w49, w45, w14, w18, w60, w66, w24, w31]),
   (0, w2.toNat, [w2, w45, w18, w14, w60, w66, w24, w31]),
   (0, w58.toNat, [w58, w45, w18, w14, w60, w66, w24, w31]),
   (0, w7.toNat, [w7, w45, w60, w14, w18, w66, w24, w31]),
   (0, w96.toNat, [w96, w45, w60, w14, w18, w66, w24, w31]),
   (0, w3.toNat, [w3, w45, w66, w14, w18, w60, w24, w31]),
   (1, w100.toNat, [w100, w66, w14, w18, w60, w24, w31]),
   (0, w100.toNat, [w100, w45, w66, w14, w18, w60, w24, w31]),
   (0, w23.toNat, [w23, w45, w24, w14, w18, w60, w66, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_28 : tab7_28.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_29 : List Frontier :=
  [(0, w53.toNat, [w53, w45, w24, w14, w18, w60, w66, w31]),
   (1, w30.toNat, [w30, w45, w14, w18, w60, w66, w24]),
   (0, w30.toNat, [w30, w45, w31, w14, w18, w60, w66, w24]),
   (0, w46.toNat, [w46, w45, w31, w14, w18, w60, w66, w24]),
   (1, w65.toNat, [w65, w14, w45, w18, w66, w24, w31]),
   (0, w65.toNat, [w65, w14, w60, w45, w18, w66, w24, w31]),
   (0, w70.toNat, [w70, w14, w66, w45, w18, w60, w24, w31]),
   (1, w72.toNat, [w72, w18, w45, w14, w66, w24, w31]),
   (0, w72.toNat, [w72, w18, w60, w45, w14, w66, w24, w31]),
   (0, w73.toNat, [w73, w18, w66, w45, w14, w60, w24, w31]),
   (1, w59.toNat, [w59, w66, w45, w14, w18, w24, w31]),
   (0, w59.toNat, [w59, w60, w66, w45, w14, w18, w24, w31]),
   (0, w67.toNat, [w67, w60, w66, w45, w14, w18, w24, w31]),
   (1, w78.toNat, [w78, w24, w45, w14, w18, w66, w31]),
   (0, w78.toNat, [w78, w60, w24, w45, w14, w18, w66, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_29 : tab7_29.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_30 : List Frontier :=
  [(1, w87.toNat, [w87, w31, w45, w14, w18, w66, w24]),
   (0, w87.toNat, [w87, w60, w31, w45, w14, w18, w66, w24]),
   (0, w82.toNat, [w82, w66, w24, w45, w14, w18, w60, w31]),
   (0, w90.toNat, [w90, w66, w31, w45, w14, w18, w60, w24]),
   (1, w52.toNat, [w52, w24, w45, w14, w18, w60, w66]),
   (0, w52.toNat, [w52, w24, w31, w45, w14, w18, w60, w66]),
   (1, w64.toNat, [w64, w66, w18, w42, w24, w31, w12]),
   (0, w64.toNat, [w64, w59, w66, w18, w42, w24, w31, w12]),
   (0, w64.toNat, [w64, w14, w66, w18, w42, w24, w31, w12]),
   (1, w71.toNat, [w71, w66, w14, w42, w24, w31, w12]),
   (0, w71.toNat, [w71, w59, w66, w14, w42, w24, w31, w12]),
   (0, w71.toNat, [w71, w18, w66, w14, w42, w24, w31, w12]),
   (0, w94.toNat, [w94, w59, w66, w14, w18, w24, w31, w12]),
   (1, w77.toNat, [w77, w66, w14, w18, w42, w31, w12]),
   (0, w77.toNat, [w77, w59, w66, w14, w18, w42, w31, w12]),
   (0, w77.toNat, [w77, w24, w66, w14, w18, w42, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_30 : tab7_30.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_31 : List Frontier :=
  [(1, w85.toNat, [w85, w66, w14, w18, w42, w24, w12]),
   (0, w85.toNat, [w85, w59, w66, w14, w18, w42, w24, w12]),
   (0, w85.toNat, [w85, w31, w66, w14, w18, w42, w24, w12]),
   (1, w61.toNat, [w61, w66, w14, w18, w42, w24, w31]),
   (0, w61.toNat, [w61, w59, w66, w14, w18, w42, w24, w31]),
   (0, w61.toNat, [w61, w12, w66, w14, w18, w42, w24, w31]),
   (1, w97.toNat, [w97, w59, w14, w18, w24, w31, w12]),
   (0, w97.toNat, [w97, w66, w59, w14, w18, w24, w31, w12]),
   (0, w97.toNat, [w97, w42, w59, w14, w18, w24, w31, w12]),
   (0, w82.toNat, [w82, w24, w59, w14, w18, w42, w31, w12]),
   (0, w69.toNat, [w69, w66, w59, w14, w18, w42, w24, w31]),
   (0, w9.toNat, [w9, w78, w14, w18, w42, w66, w31, w12]),
   (0, w80.toNat, [w80, w78, w14, w18, w42, w66, w31, w12]),
   (0, w17.toNat, [w17, w78, w18, w14, w42, w66, w31, w12]),
   (0, w81.toNat, [w81, w78, w18, w14, w42, w66, w31, w12]),
   (0, w23.toNat, [w23, w78, w42, w14, w18, w66, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_31 : tab7_31.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_32 : List Frontier :=
  [(0, w103.toNat, [w103, w78, w42, w14, w18, w66, w31, w12]),
   (0, w59.toNat, [w59, w78, w66, w14, w18, w42, w31, w12]),
   (0, w83.toNat, [w83, w78, w66, w14, w18, w42, w31, w12]),
   (0, w6.toNat, [w6, w78, w31, w14, w18, w42, w66, w12]),
   (1, w102.toNat, [w102, w78, w14, w18, w42, w66, w12]),
   (0, w102.toNat, [w102, w78, w31, w14, w18, w42, w66, w12]),
   (0, w7.toNat, [w7, w78, w12, w14, w18, w42, w66, w31]),
   (1, w79.toNat, [w79, w78, w14, w18, w42, w66, w31]),
   (0, w79.toNat, [w79, w78, w12, w14, w18, w42, w66, w31]),
   (2, w97.toNat, [w97, w78, w14, w18, w31, w12]),
   (1, w97.toNat, [w97, w42, w78, w14, w18, w31, w12]),
   (1, w97.toNat, [w97, w66, w78, w14, w18, w31, w12]),
   (0, w97.toNat, [w97, w42, w66, w78, w14, w18, w31, w12]),
   (0, w90.toNat, [w90, w66, w31, w78, w14, w18, w42, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_32 : tab7_32.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_33 : List Frontier :=
  [(0, w13.toNat, [w13, w14, w24, w18, w42, w60, w66, w31]),
   (0, w29.toNat, [w29, w18, w24, w14, w42, w60, w66, w31]),
   (0, w53.toNat, [w53, w42, w24, w14, w18, w60, w66, w31]),
   (1, w79.toNat, [w79, w24, w14, w18, w42, w66, w31]),
   (0, w79.toNat, [w79, w26, w24, w14, w18, w42, w66, w31]),
   (0, w79.toNat, [w79, w60, w24, w14, w18, w42, w66, w31]),
   (0, w84.toNat, [w84, w66, w24, w14, w18, w42, w60, w31]),
   (0, w27.toNat, [w27, w14, w26, w18, w42, w60, w66, w31]),
   (1, w78.toNat, [w78, w26, w14, w18, w42, w66, w31]),
   (0, w78.toNat, [w78, w24, w26, w14, w18, w42, w66, w31]),
   (0, w78.toNat, [w78, w60, w26, w14, w18, w42, w66, w31]),
   (0, w82.toNat, [w82, w66, w26, w14, w18, w42, w60, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_33 : tab7_33.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_34 : List Frontier :=
  [(1, w52.toNat, [w52, w26, w14, w18, w42, w60, w66]),
   (0, w52.toNat, [w52, w24, w26, w14, w18, w42, w60, w66]),
   (0, w52.toNat, [w52, w31, w26, w14, w18, w42, w60, w66]),
   (0, w65.toNat, [w65, w14, w26, w24, w18, w42, w66, w31]),
   (1, w36.toNat, [w36, w26, w24, w18, w42, w60, w66]),
   (0, w36.toNat, [w36, w14, w26, w24, w18, w42, w60, w66]),
   (0, w36.toNat, [w36, w31, w26, w24, w18, w42, w60, w66]),
   (0, w72.toNat, [w72, w18, w26, w24, w14, w42, w66, w31]),
   (1, w39.toNat, [w39, w26, w24, w14, w42, w60, w66]),
   (0, w39.toNat, [w39, w18, w26, w24, w14, w42, w60, w66]),
   (0, w39.toNat, [w39, w31, w26, w24, w14, w42, w60, w66]),
   (1, w97.toNat, [w97, w26, w24, w14, w18, w60, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_34 : tab7_34.all (negativeCheck run7) = true := by
  decide +kernel

def tab7_35 : List Frontier :=
  [(0, w97.toNat, [w97, w42, w26, w24, w14, w18, w60, w31]),
   (0, w97.toNat, [w97, w66, w26, w24, w14, w18, w60, w31]),
   (0, w30.toNat, [w30, w42, w26, w24, w14, w18, w60, w66]),
   (0, w59.toNat, [w59, w66, w26, w24, w14, w18, w42, w31]),
   (1, w87.toNat, [w87, w26, w24, w14, w18, w42, w66]),
   (0, w87.toNat, [w87, w60, w26, w24, w14, w18, w42, w66]),
   (0, w87.toNat, [w87, w31, w26, w24, w14, w18, w42, w66])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked7_35 : tab7_35.all (negativeCheck run7) = true := by
  decide +kernel

def table7 : List Frontier :=
  tab7_0 ++ tab7_1 ++ tab7_2 ++ tab7_3 ++ tab7_4 ++ tab7_5 ++ tab7_6 ++ tab7_7 ++ tab7_8 ++ tab7_9 ++ tab7_10 ++ tab7_11 ++ tab7_12 ++ tab7_13 ++ tab7_14 ++ tab7_15 ++ tab7_16 ++ tab7_17 ++ tab7_18 ++ tab7_19 ++ tab7_20 ++ tab7_21 ++ tab7_22 ++ tab7_23 ++ tab7_24 ++ tab7_25 ++ tab7_26 ++ tab7_27 ++ tab7_28 ++ tab7_29 ++ tab7_30 ++ tab7_31 ++ tab7_32 ++ tab7_33 ++ tab7_34 ++ tab7_35

theorem checkedTable7 : table7.all (negativeCheck run7) = true := by
  simp only [table7, List.all_append, checked7_0, checked7_1, checked7_2, checked7_3, checked7_4, checked7_5, checked7_6, checked7_7, checked7_8, checked7_9, checked7_10, checked7_11, checked7_12, checked7_13, checked7_14, checked7_15, checked7_16, checked7_17, checked7_18, checked7_19, checked7_20, checked7_21, checked7_22, checked7_23, checked7_24, checked7_25, checked7_26, checked7_27, checked7_28, checked7_29, checked7_30, checked7_31, checked7_32, checked7_33, checked7_34, checked7_35, Bool.and_self]

def cut7 (e last : Nat) (ws : List W) : Bool :=
  if table7.contains (e, last, ws) then false else run7 e last ws

theorem cut7_eq : cut7 = optimized 7 :=
  (cut_eq run7 table7 checkedTable7).trans run7_eq

def run8 := fromLayer cut7
theorem run8_eq : run8 = optimized 8 := fromLayer_eq 5 cut7_eq

def tab8_0 : List Frontier :=
  [(1, w21.toNat, [w21, w14, w42, w60, w66, w24, w31, w12]),
   (0, w21.toNat, [w21, w14, w18, w42, w60, w66, w24, w31, w12]),
   (0, w47.toNat, [w47, w14, w42, w18, w60, w66, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_0 : tab8_0.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_1 : List Frontier :=
  [(1, w65.toNat, [w65, w14, w18, w42, w66, w24, w31, w12]),
   (0, w65.toNat, [w65, w14, w60, w18, w42, w66, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_1 : tab8_1.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_2 : List Frontier :=
  [(0, w8.toNat, [w8, w14, w66, w18, w42, w60, w24, w31, w12]),
   (0, w70.toNat, [w70, w14, w66, w18, w42, w60, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_2 : tab8_2.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_3 : List Frontier :=
  [(0, w9.toNat, [w9, w14, w24, w18, w42, w60, w66, w31, w12]),
   (0, w27.toNat, [w27, w14, w24, w18, w42, w60, w66, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_3 : tab8_3.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_4 : List Frontier :=
  [(0, w0.toNat, [w0, w14, w31, w18, w42, w60, w66, w24, w12]),
   (2, w36.toNat, [w36, w18, w42, w60, w66, w24, w12]),
   (1, w36.toNat, [w36, w14, w18, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_4 : tab8_4.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_5 : List Frontier :=
  [(1, w36.toNat, [w36, w31, w18, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_5 : tab8_5.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_6 : List Frontier :=
  [(0, w36.toNat, [w36, w14, w31, w18, w42, w60, w66, w24, w12]),
   (1, w10.toNat, [w10, w14, w18, w42, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_6 : tab8_6.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_7 : List Frontier :=
  [(0, w10.toNat, [w10, w14, w12, w18, w42, w60, w66, w24, w31]),
   (0, w15.toNat, [w15, w14, w12, w18, w42, w60, w66, w24, w31]),
   (0, w55.toNat, [w55, w18, w42, w14, w60, w66, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_7 : tab8_7.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_8 : List Frontier :=
  [(1, w72.toNat, [w72, w18, w14, w42, w66, w24, w31, w12]),
   (0, w72.toNat, [w72, w18, w60, w14, w42, w66, w24, w31, w12]),
   (0, w16.toNat, [w16, w18, w66, w14, w42, w60, w24, w31, w12]),
   (0, w73.toNat, [w73, w18, w66, w14, w42, w60, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_8 : tab8_8.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_9 : List Frontier :=
  [(0, w17.toNat, [w17, w18, w24, w14, w42, w60, w66, w31, w12]),
   (0, w28.toNat, [w28, w18, w24, w14, w42, w60, w66, w31, w12]),
   (0, w1.toNat, [w1, w18, w31, w14, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_9 : tab8_9.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_10 : List Frontier :=
  [(2, w39.toNat, [w39, w14, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_10 : tab8_10.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_11 : List Frontier :=
  [(1, w39.toNat, [w39, w18, w14, w42, w60, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_11 : tab8_11.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_12 : List Frontier :=
  [(1, w39.toNat, [w39, w31, w14, w42, w60, w66, w24, w12]),
   (0, w39.toNat, [w39, w18, w31, w14, w42, w60, w66, w24, w12]),
   (0, w2.toNat, [w2, w18, w12, w14, w42, w60, w66, w24, w31]),
   (2, w20.toNat, [w20, w14, w42, w60, w66, w24, w31]),
   (1, w20.toNat, [w20, w18, w14, w42, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_12 : tab8_12.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_13 : List Frontier :=
  [(1, w20.toNat, [w20, w12, w14, w42, w60, w66, w24, w31]),
   (0, w20.toNat, [w20, w18, w12, w14, w42, w60, w66, w24, w31]),
   (0, w95.toNat, [w95, w42, w60, w14, w18, w66, w24, w31, w12]),
   (0, w3.toNat, [w3, w42, w66, w14, w18, w60, w24, w31, w12]),
   (2, w97.toNat, [w97, w14, w18, w60, w24, w31, w12]),
   (1, w97.toNat, [w97, w42, w14, w18, w60, w24, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_13 : tab8_13.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_14 : List Frontier :=
  [(1, w97.toNat, [w97, w66, w14, w18, w60, w24, w31, w12]),
   (0, w97.toNat, [w97, w42, w66, w14, w18, w60, w24, w31, w12]),
   (0, w23.toNat, [w23, w42, w24, w14, w18, w60, w66, w31, w12]),
   (0, w51.toNat, [w51, w42, w24, w14, w18, w60, w66, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_14 : tab8_14.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_15 : List Frontier :=
  [(1, w30.toNat, [w30, w42, w14, w18, w60, w66, w24, w12]),
   (0, w30.toNat, [w30, w42, w31, w14, w18, w60, w66, w24, w12]),
   (0, w43.toNat, [w43, w42, w31, w14, w18, w60, w66, w24, w12]),
   (0, w4.toNat, [w4, w42, w12, w14, w18, w60, w66, w24, w31]),
   (2, w45.toNat, [w45, w14, w18, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_15 : tab8_15.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_16 : List Frontier :=
  [(1, w45.toNat, [w45, w42, w14, w18, w60, w66, w24, w31]),
   (1, w45.toNat, [w45, w12, w14, w18, w60, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_16 : tab8_16.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_17 : List Frontier :=
  [(0, w45.toNat, [w45, w42, w12, w14, w18, w60, w66, w24, w31]),
   (1, w59.toNat, [w59, w66, w14, w18, w42, w24, w31, w12]),
   (0, w59.toNat, [w59, w60, w66, w14, w18, w42, w24, w31, w12]),
   (0, w67.toNat, [w67, w60, w66, w14, w18, w42, w24, w31, w12]),
   (0, w5.toNat, [w5, w60, w24, w14, w18, w42, w66, w31, w12]),
   (2, w78.toNat, [w78, w14, w18, w42, w66, w31, w12]),
   (1, w78.toNat, [w78, w60, w14, w18, w42, w66, w31, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_17 : tab8_17.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_18 : List Frontier :=
  [(1, w78.toNat, [w78, w24, w14, w18, w42, w66, w31, w12]),
   (0, w78.toNat, [w78, w60, w24, w14, w18, w42, w66, w31, w12]),
   (0, w6.toNat, [w6, w60, w31, w14, w18, w42, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_18 : tab8_18.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_19 : List Frontier :=
  [(2, w87.toNat, [w87, w14, w18, w42, w66, w24, w12]),
   (1, w87.toNat, [w87, w60, w14, w18, w42, w66, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_19 : tab8_19.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_20 : List Frontier :=
  [(1, w87.toNat, [w87, w31, w14, w18, w42, w66, w24, w12]),
   (0, w87.toNat, [w87, w60, w31, w14, w18, w42, w66, w24, w12]),
   (0, w7.toNat, [w7, w60, w12, w14, w18, w42, w66, w24, w31]),
   (2, w63.toNat, [w63, w14, w18, w42, w66, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_20 : tab8_20.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_21 : List Frontier :=
  [(1, w63.toNat, [w63, w60, w14, w18, w42, w66, w24, w31]),
   (1, w63.toNat, [w63, w12, w14, w18, w42, w66, w24, w31]),
   (0, w63.toNat, [w63, w60, w12, w14, w18, w42, w66, w24, w31]),
   (0, w82.toNat, [w82, w66, w24, w14, w18, w42, w60, w31, w12]),
   (0, w90.toNat, [w90, w66, w31, w14, w18, w42, w60, w24, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_21 : tab8_21.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_22 : List Frontier :=
  [(1, w69.toNat, [w69, w66, w14, w18, w42, w60, w24, w31]),
   (0, w69.toNat, [w69, w66, w12, w14, w18, w42, w60, w24, w31])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_22 : tab8_22.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_23 : List Frontier :=
  [(1, w52.toNat, [w52, w24, w14, w18, w42, w60, w66, w12]),
   (0, w52.toNat, [w52, w24, w31, w14, w18, w42, w60, w66, w12])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_23 : tab8_23.all (negativeCheck run8) = true := by
  decide +kernel

def tab8_24 : List Frontier :=
  [(1, w26.toNat, [w26, w24, w14, w18, w42, w60, w66, w31]),
   (0, w26.toNat, [w26, w24, w12, w14, w18, w42, w60, w66, w31]),
   (0, w34.toNat, [w34, w31, w12, w14, w18, w42, w60, w66, w24])]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem checked8_24 : tab8_24.all (negativeCheck run8) = true := by
  decide +kernel

def table8 : List Frontier :=
  tab8_0 ++ tab8_1 ++ tab8_2 ++ tab8_3 ++ tab8_4 ++ tab8_5 ++ tab8_6 ++ tab8_7 ++ tab8_8 ++ tab8_9 ++ tab8_10 ++ tab8_11 ++ tab8_12 ++ tab8_13 ++ tab8_14 ++ tab8_15 ++ tab8_16 ++ tab8_17 ++ tab8_18 ++ tab8_19 ++ tab8_20 ++ tab8_21 ++ tab8_22 ++ tab8_23 ++ tab8_24

theorem checkedTable8 : table8.all (negativeCheck run8) = true := by
  simp only [table8, List.all_append, checked8_0, checked8_1, checked8_2, checked8_3, checked8_4, checked8_5, checked8_6, checked8_7, checked8_8, checked8_9, checked8_10, checked8_11, checked8_12, checked8_13, checked8_14, checked8_15, checked8_16, checked8_17, checked8_18, checked8_19, checked8_20, checked8_21, checked8_22, checked8_23, checked8_24, Bool.and_self]

def cut8 (e last : Nat) (ws : List W) : Bool :=
  if table8.contains (e, last, ws) then false else run8 e last ws

theorem cut8_eq : cut8 = optimized 8 :=
  (cut_eq run8 table8 checkedTable8).trans run8_eq

def optRoot := fromLayer cut8

theorem optRoot_eq : optRoot = optimized 9 := fromLayer_eq 6 cut8_eq

theorem inputs_nodup : inputs.Nodup := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 80000000 in
theorem all_front : inputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != -1) || !(optRoot (10 - l.length) 0 l)) = true := by
  decide +kernel

theorem minor_reject {k : Nat} (hk : k ≤ 9)
    (h : build basicOps goal k inputs.toFinset) : False := by
  obtain ⟨gs, hlen, hord, S, hsub, hl⟩ := normalize_build BitVec.toNat h
  have hlenk : gs.length ≤ 9 := Nat.le_trans hlen hk
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := chain_card hl
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcuts : cuts l = -1 := cuts_full (hlS ▸ hl)
  have hsearch := optimized_complete 9 l (10 - l.length) 0 gs hnd hlenk (by omega) hord (hlS ▸ hl)
  rw [← optRoot_eq] at hsearch
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (10 < l.length) = false := by simp; omega
  have h5 : (cuts l != -1) = false := by simp [hcuts]
  rw [h4, h5, hsearch] at hrow
  exact Bool.noConfusion hrow

theorem full_reject (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 11)
    (hr : Represents A C) : False := by
  have hw : represents fullInputs.toFinset fullInputs := by
    intro w hw
    exact Or.inr (Or.inr (List.mem_toFinset.mpr hw))
  have hb : build truthSet fullGoal C.gates.length fullInputs.toFinset :=
    compile fullGoal (by decide) (by decide) C.gates C.output hm fullInputs
      fullInputs.toFinset hw (full_rows_eval C hr)
  obtain ⟨gs, hlen, s, hsub, hchain⟩ := compress_chain hb
  have hzero := two_projected_zeros hsub hchain
  obtain ⟨k, hcost, hp⟩ := projection hchain
  have mapped : project fullInputs.toFinset = inputs.toFinset := by decide +kernel
  have sub : project s ⊆ inputs.toFinset := mapped ▸ project_mono hsub
  apply minor_reject (k := k) _ (build_mono sub hp)
  have hsize : C.gates.length ≤ 11 := hs
  omega

end PEqualNP.Outside.L_meta_60776_aux

theorem PEqualNP.Outside.L_meta_60776 :
    ¬ (PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (288507 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  rintro ⟨C, hm, hs, hr⟩
  exact PEqualNP.Outside.L_meta_60776_aux.full_reject C hm hs hr
