import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPT2CatCode
import imbrie.QPT2Code

/-! # QPBXR1 · REC-rows primitives (package R1)

Window geometry, tag soundness, and machine trace primitives for the REC-rows pipeline:

* Part 1: `winS` is a contiguous site interval (`winS_contig`); the row windows of a tag lie in
  its largest window (`wok_sinfo`).
* Part 2: tag soundness along `texW` (`TSound`, `snd_texShellAt`, `LOK`).
* Part 3: machine trace primitives (`Cl`, `FSpec`, `FSpec_node`, `shell_rows`, `keptRowsOf_un`,
  `keptRowsOf_word`).
* Part 4: `rows_histOps`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS QPT2Cat QPT2Code

namespace QPBXR1

open QPBXT

/-! ## Part 1: windows -/

section Win
variable {L : ℕ}

theorem mem_img {S : Finset (Fin L)} {x : ℤ} :
    x ∈ QPBXT.img S ↔ ∃ s ∈ S, ((s : ℕ) : ℤ) = x := by
  simp [QPBXT.img]

theorem cellOf_mono (Pt : Partition L) {a b : Fin L} (h : a ≤ b) :
    (Pt.cellOf a).val ≤ (Pt.cellOf b).val := by
  by_contra hc
  have hlt : Pt.cellOf b < Pt.cellOf a := by
    have := not_le.mp hc
    exact this
  have := Pt.cell_lt hlt (Pt.mem_cellOf b) (Pt.mem_cellOf a)
  exact absurd h (not_le.mpr this)

/-- **`winS` is a contiguous site interval.** -/
theorem winS_contig (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) {a b c : Fin L}
    (ha : a ∈ QLWin.winS Pt B l r) (hb : b ∈ QLWin.winS Pt B l r) (hac : a ≤ c) (hcb : c ≤ b) :
    c ∈ QLWin.winS Pt B l r := by
  rw [QLWin.mem_winS] at ha hb ⊢
  have h1 := cellOf_mono Pt hac
  have h2 := cellOf_mono Pt hcb
  omega

theorem winS_mono (Pt : Partition L) (B : Finset (Fin Pt.n)) {l l' r r' : ℕ} (hl : l ≤ l')
    (hr : r ≤ r') : QLWin.winS Pt B l r ⊆ QLWin.winS Pt B l' r' := by
  intro s hs
  rw [QLWin.mem_winS] at hs ⊢
  omega

theorem winS_nonempty (Pt : Partition L) (B : Finset (Fin Pt.n)) (l r : ℕ) (hn : 0 < Pt.n) :
    (QLWin.winS Pt B l r).Nonempty := by
  have hc : ∃ c : Fin Pt.n, PX.lo B ≤ c.val + l ∧ c.val ≤ PX.hi B + r := by
    by_cases hB : B.Nonempty
    · have hlt : PX.lo B < Pt.n := by
        have : PX.lo B = (B.min' hB).val := by simp [PX.lo, hB]
        rw [this]
        exact (B.min' hB).isLt
      exact ⟨⟨PX.lo B, hlt⟩, by simp, by
        have := QLWin.lo_le_hi hB
        simp only
        omega⟩
    · refine ⟨⟨0, hn⟩, ?_, ?_⟩
      · simp [PX.lo, hB]
      · simp [PX.hi, hB]
  obtain ⟨c, hc1, hc2⟩ := hc
  obtain ⟨s, hs⟩ := Pt.cell_nonempty c
  refine ⟨s, ?_⟩
  rw [QLWin.mem_winS, Pt.cellOf_eq hs]
  exact ⟨hc1, hc2⟩

/-- The sites of `S` as integers (re-use of `QPBXT.img`): everything of the hull of `W` that is a
site lies in `S`, if `W ⊆ S` is contiguous. -/
theorem ivOf_sub (W S : Finset (Fin L))
    (hcont : ∀ a ∈ W, ∀ b ∈ W, ∀ c : Fin L, a ≤ c → c ≤ b → c ∈ W) (hWS : W ⊆ S)
    (hne : 0 < L → W.Nonempty) :
    ∀ x : ℤ, (QPBXT.ivOf W).lo ≤ x → x ≤ (QPBXT.ivOf W).hi →
      x ∈ QPBXT.img S ∨ x ∉ QPBXT.img (Finset.univ : Finset (Fin L)) := by
  intro x hx1 hx2
  by_cases h : W.Nonempty
  · left
    have e1 : (QPBXT.ivOf W).lo = ((W.min' h : Fin L) : ℕ) := by unfold QPBXT.ivOf; split_ifs; rfl
    have e2 : (QPBXT.ivOf W).hi = ((W.max' h : Fin L) : ℕ) := by unfold QPBXT.ivOf; split_ifs; rfl
    rw [e1] at hx1
    rw [e2] at hx2
    have hmax : ((W.max' h : Fin L) : ℕ) < L := (W.max' h).isLt
    have hx0 : 0 ≤ x := le_trans (by positivity) hx1
    have hxL : x.toNat < L := by omega
    have hc : (⟨x.toNat, hxL⟩ : Fin L) ∈ W := by
      refine hcont _ (W.min'_mem h) _ (W.max'_mem h) _ ?_ ?_
      · rw [Fin.le_def]; simp only; omega
      · rw [Fin.le_def]; simp only; omega
    rw [mem_img]
    exact ⟨_, hWS hc, Int.toNat_of_nonneg hx0⟩
  · right
    have e1 : (QPBXT.ivOf W).lo = 0 := by unfold QPBXT.ivOf; split_ifs; rfl
    have e2 : (QPBXT.ivOf W).hi = 0 := by unfold QPBXT.ivOf; split_ifs; rfl
    rw [e1] at hx1
    rw [e2] at hx2
    have hx : x = 0 := le_antisymm hx2 hx1
    subst hx
    intro hm
    rw [mem_img] at hm
    obtain ⟨s, -, -⟩ := hm
    exact h (hne (Fin.pos s))

end Win

/-- The row-window condition of a tag: every site of a row window which is a site of the chain
lies in the label sites `σ.S`. -/
def WOK {L : ℕ} (σ : SInfo L) : Prop :=
  ∀ I ∈ σ.wins, ∀ x : ℤ, I.lo ≤ x → x ≤ I.hi →
    x ∈ QPBXT.img σ.S ∨ x ∉ QPBXT.img (Finset.univ : Finset (Fin L))

theorem depths_le {ι : Type} (t : ShellIx ι) : ∀ p ∈ depths t, p.1 ≤ QLWin.dl t ∧ p.2 ≤ QLWin.dr t := by
  intro p hp
  cases t <;> simp [depths, QLWin.dl, QLWin.dr] at hp ⊢ <;> rcases hp with rfl | rfl | rfl <;>
    simp

theorem wok_sinfo {L : ℕ} (P : Params) (j : ℕ) (Y : GState L) (i : Y.st.ord.idx)
    (t : ShellIx Y.st.aIdx) : WOK (sinfo P j Y i t) := by
  intro I hI x hx1 hx2
  simp only [sinfo, List.mem_map] at hI
  obtain ⟨p, hp, rfl⟩ := hI
  have hle := depths_le t p hp
  refine ivOf_sub _ _ ?_ ?_ ?_ x hx1 hx2
  · intro a ha b hb c hac hcb
    exact winS_contig _ _ _ _ ha hb hac hcb
  · exact winS_mono _ _ hle.1 hle.2
  · intro hL
    refine winS_nonempty _ _ _ _ ?_
    by_contra hn
    have hn0 : Y.st.part.n = 0 := by omega
    have h1 := Y.st.part.last
    have h0 := Y.st.part.zero
    have : (Fin.last Y.st.part.n) = (0 : Fin (Y.st.part.n + 1)) := by
      apply Fin.ext; simp [hn0]
    rw [this, h0] at h1
    omega

/-! ## Part 2: tag soundness -/

section Sound
variable {L : ℕ}

/-- Every shell node of the expression carries a tag with `WOK`. -/
def TSound : TEx L → Prop
  | .leaf _ _ => True
  | .pinch e => TSound e
  | .offd e => TSound e
  | .res _ e n sh _ => TSound e ∧ ∀ k : Fin n, TSound (sh k)
  | .conj _ e => TSound e
  | .word _ s m sh => TSound s ∧ ∀ k : Fin m, TSound (sh k)
  | .shell σ _ _ p n cs => WOK σ ∧ TSound p ∧ ∀ k : Fin n, TSound (cs k)
  | .note _ e => TSound e

/-- Soundness of all entries of a tagged ledger. -/
structure Snd {Y : GState L} (e : TExP Y) : Prop where
  ord : ∀ i, TSound (e.ord i)
  pend : ∀ q, TSound (e.pend q)
  atom : ∀ a, TSound (e.atom a)

theorem snd_start (Y : GState L) : Snd (TExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : TExP Y} (he : Snd e)
include he

theorem snd_tshExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    TSound (tshExC P j e c i t) :=
  ⟨wok_sinfo P j Y i t, he.ord i, fun _ => he.atom _⟩

theorem snd_tshEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : TSound (tshEx P j e i t) :=
  snd_tshExC P j he _ i t

theorem snd_tshellEx (x : Weak.AccIx P Y.st) : TSound (tshellEx P j e x) :=
  snd_tshEx P j he _ _

theorem snd_tresEx (i : Y.st.ord.idx) : TSound (tresEx P j e i) :=
  ⟨he.ord i, fun _ => snd_tshEx P j he _ _⟩

theorem snd_tseedEx (s : Weak.Seed P Y.st) : TSound (tseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact he.ord i
  · exact he.ord i
  · exact he.ord i
  · exact snd_tresEx P j he i
  · exact he.ord i

theorem snd_twordEx (w : Weak.Word P Y.st) : TSound (twordEx P j e w) :=
  ⟨snd_tseedEx P j he _, fun _ => snd_tshellEx P j he _⟩

theorem snd_pass : Snd (e.pass P j) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show TSound (TEx.note _ (texPassOrd P j e x))
    rcases x with i | w
    · exact he.ord _
    · exact snd_twordEx P j he _
  · show TSound (TEx.note _ (texPassPend P j e x))
    rcases x with ((q | i | w | w) | z)
    · exact he.pend q
    · exact snd_tresEx P j he _
    · exact snd_twordEx P j he _
    · exact ⟨he.pend _, fun _ => snd_tshellEx P j he _⟩
    · exact ⟨snd_tresEx P j he _, fun _ => snd_tshellEx P j he _⟩
  · show TSound (TEx.note _ (texPassAtom P e x))
    rcases x with a | i
    · exact he.atom a
    · exact he.ord _

end Pass

theorem snd_step {Z : GState L} {e : TExP Z} (he : Snd e) (g : GData Z) : Snd (e.step g) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show TSound (TEx.note _ (texStepOrd e g x))
    rcases x with i | q
    · exact he.ord _
    · exact he.pend _
  · exact he.pend _
  · show TSound (TEx.note _ (texStepAtom e g x))
    rcases x with j | τ
    · exact he.atom _
    · trivial

theorem snd_texW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg) : ∀ j, Snd (texW P par D gate Y0 R0 j)
  | 0 => snd_start Y0
  | j + 1 => snd_step (snd_pass P j (snd_texW P par D gate Y0 R0 j)) _

theorem snd_texShellAt (F : QPRun.RuleFam) (γ : ℝ) (ω : Disorder) (L j : ℕ)
    (i : (QPT2Cover.St F γ ω L j).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L j).aIdx) :
    TSound (texShellAt F γ ω L j i t) :=
  snd_tshExC (F.Pr γ ω) j (snd_texW _ _ _ _ _ _ j : Snd (texAt F γ ω L j)) 1 i t

/-- The soundness of a labeled monomial: shell slots carry `σ.S` and a `WOK` tag. -/
def LOK : LEx L → Prop
  | .opq _ => True
  | .un k S _ _ a => (match k with
      | .shell σ _ _ _ _ => S = σ.S ∧ WOK σ
      | _ => True) ∧ LOK a
  | .word _ _ _ _ a0 _ _ _ _ as => LOK a0 ∧ ∀ k, LOK (as k)

end Sound

/-! ## Part 3: the machine trace of `fl` -/

section Machine
variable {L : ℕ}

/-- A running label is `false` off the sites of the chain. -/
def Cl (L : ℕ) (r : ℤ → Bool) : Prop :=
  ∀ x : ℤ, x ∉ QPBXT.img (Finset.univ : Finset (Fin L)) → r x = false

theorem img_sub_univ (S : Finset (Fin L)) : QPBXT.img S ⊆ QPBXT.img (Finset.univ : Finset (Fin L)) := by
  intro x hx
  rw [mem_img] at hx ⊢
  obtain ⟨s, -, hs⟩ := hx
  exact ⟨s, Finset.mem_univ _, hs⟩

theorem chargeOf_sub (r : ℤ → Bool) (W T : Finset ℤ) : chargeOf r W T ⊆ W :=
  Finset.filter_subset _ _

theorem tgt_sub (S : Finset (Fin L)) (z plus : Config L) : tgt S z plus ⊆ QPBXT.img S := by
  intro x hx
  rw [tgt, mem_img] at hx
  obtain ⟨s, hs, h⟩ := hx
  rw [mem_img]
  exact ⟨s, (Finset.mem_filter.mp hs).1, h⟩

theorem cl_flip {r : ℤ → Bool} (hr : Cl L r) {ch : Finset ℤ}
    (hch : ch ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) : Cl L (flipSet r ch) := by
  intro x hx
  have h1 : x ∉ ch := fun h => hx (hch h)
  simp [flipSet, hr x hx, h1]

theorem flip_chargeOf (r : ℤ → Bool) (W T : Finset ℤ) (hT : T ⊆ W) (x : ℤ)
    (hx : x ∈ W ∨ r x = false) : flipSet r (chargeOf r W T) x = decide (x ∈ T) := by
  by_cases hW : x ∈ W
  · by_cases hxT : x ∈ T <;> cases hr : r x <;> simp [flipSet, chargeOf, hW, hxT, hr]
  · have hr : r x = false := hx.resolve_left hW
    have hxT : x ∉ T := fun h => hW (hT h)
    simp [flipSet, chargeOf, hW, hxT, hr]

/-! ### The machine's reading of a row -/

/-- The row emitted by `.row t lo len` in the state `s`. -/
def mkRow (s : MSt) (w : ℕ × ℤ × ℕ) : KRow :=
  ⟨w.1, mkIv s.cur (w.2.1, w.2.2), upIn s.zl (mkIv s.cur (w.2.1, w.2.2)),
    upIn s.zr (mkIv s.cur (w.2.1, w.2.2))⟩

theorem exec_rowOps (rows : List (ℕ × ℤ × ℕ)) :
    ∀ s : MSt, execOps (rowOps rows) s = some { s with rows := s.rows ++ rows.map (mkRow s) } := by
  induction rows with
  | nil => intro s; simp [rowOps, execOps]
  | cons w ws ih =>
    intro s
    have h1 : step (.row w.1 w.2.1 w.2.2) s = some { s with rows := s.rows ++ [mkRow s w] } := rfl
    simp only [rowOps, List.map_cons, execOps, h1, Option.bind_some] at ih ⊢
    rw [ih]
    simp [mkRow, List.append_assoc]

theorem compileL_append (fs fs' : List Flow) : compileL (fs ++ fs') = compileL fs ++ compileL fs' := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [compileL, ih, List.append_assoc]

/-- **Trace of a list of flows**: from the cursor `c` and machine label `r`, the flows return to the
cursor, `zl`, stack, mask, history and pivots, leave the running label `r'` and append `X` to
the rows. -/
def FSpec (fs : List Flow) (c : ℤ) (r r' : ℤ → Bool) (X : List KRow) : Prop :=
  ∀ s : MSt, s.cur = c → s.zr = r → ∃ s', execOps (compileL fs) s = some s' ∧ s'.cur = c ∧
    s'.zl = s.zl ∧ s'.zr = r' ∧ s'.stack = s.stack ∧ s'.rows = s.rows ++ X ∧
    s'.mask = s.mask ∧ s'.hist = s.hist ∧ s'.piv = s.piv

theorem FSpec_nil (c : ℤ) (r : ℤ → Bool) : FSpec [] c r r [] := by
  intro s hc hr
  exact ⟨s, rfl, hc, rfl, hr, rfl, by simp, rfl, rfl, rfl⟩

theorem FSpec_append {fs fs' : List Flow} {c : ℤ} {r r' r'' : ℤ → Bool} {X X' : List KRow}
    (h : FSpec fs c r r' X) (h' : FSpec fs' c r' r'' X') : FSpec (fs ++ fs') c r r'' (X ++ X') := by
  intro s hc hr
  obtain ⟨s1, e1, c1, l1, r1, st1, ro1, m1, h1, p1⟩ := h s hc hr
  obtain ⟨s2, e2, c2, l2, r2, st2, ro2, m2, h2, p2⟩ := h' s1 c1 r1
  refine ⟨s2, ?_, c2, l2.trans l1, r2, st2.trans st1, ?_, m2.trans m1, h2.trans h1, p2.trans p1⟩
  · rw [compileL_append, execOps_append, e1, Option.bind_some, e2]
  · rw [ro2, ro1, List.append_assoc]

theorem bitAt_ofFn (ch : Finset ℤ) (h : ch.Nonempty) (x : ℤ) :
    bitAt (ch.min' h) (List.ofFn (n := (ch.max' h - ch.min' h).toNat + 1)
      fun i => decide (ch.min' h + (i : ℕ) ∈ ch)) x = decide (x ∈ ch) := by
  unfold bitAt
  by_cases h1 : ch.min' h ≤ x
  · simp only [h1, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hlt : (x - ch.min' h).toNat < (ch.max' h - ch.min' h).toNat + 1
    · have e' : ch.min' h + max (x - ch.min' h) 0 = x := by omega
      simp [hlt, e']
    · have hx : x ∉ ch := fun hx => hlt (by have := ch.le_max' x hx; omega)
      simp [hlt, hx]
  · have hx : x ∉ ch := fun hx => h1 (ch.min'_le x hx)
    simp [h1, hx]

theorem exec_port (d : ℤ) (q : List Bool) (s : MSt) :
    execOps (compileL [Flow.port d q]) s = some { s with zr := xorAt s.zr (s.cur + d) q } := by
  simp [compileL, QPT2Code.compile, QPT2Cat.execOps, QPT2Cat.step]

theorem FSpec_portOf (c : ℤ) (ch : Finset ℤ) (r : ℤ → Bool) :
    FSpec [portOf c ch] c r (flipSet r ch) [] := by
  intro s hc hr
  have key : ∃ d q, portOf c ch = Flow.port d q ∧ xorAt s.zr (s.cur + d) q = flipSet r ch := by
    unfold portOf
    split_ifs with h
    · refine ⟨_, _, rfl, ?_⟩
      funext x
      have : s.cur + (ch.min' h - c) = ch.min' h := by omega
      rw [this, ← hr]
      simp only [xorAt, flipSet, bitAt_ofFn]
    · refine ⟨0, [], rfl, ?_⟩
      have hch : ch = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      funext x
      simp [xorAt, flipSet, bitAt, hch, hr]
  obtain ⟨d, q, hp, hx⟩ := key
  rw [hp]
  refine ⟨{ s with zr := flipSet r ch }, ?_, hc, rfl, rfl, rfl, by simp, rfl, rfl, rfl⟩
  rw [exec_port, hx]

theorem FSpec_node (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) (c : ℤ) (r r2 : ℤ → Bool)
    (Xk Xr : List KRow) (hk : FSpec kids (c + d) r r2 Xk)
    (hr : ∀ s : MSt, s.cur = c + d → s.zl = r → s.zr = r2 → rows.map (mkRow s) = Xr) :
    FSpec [Flow.node d Kind.word kids rows] c r r2 (Xk ++ Xr) := by
  intro s hc hz
  let s1 : MSt := ⟨s.cur + d, s.zr, s.zr, (s.cur, s.zl, s.zr) :: s.stack, s.mask, s.hist, s.rows, s.piv⟩
  have e1 : execOps [.push, .move d, .copyRL] s = some s1 := rfl
  obtain ⟨s2, h2, c2, l2, r2', st2, ro2, m2, hh2, p2⟩ := hk s1 (congrArg (· + d) hc) hz
  have hrr : rows.map (mkRow s2) = Xr := hr s2 c2 (l2.trans hz) r2'
  let s4 : MSt := ⟨s.cur, s.zl, s2.zr, s.stack, s2.mask, s2.hist, s2.rows ++ rows.map (mkRow s2), s2.piv⟩
  have hrun : execOps (compileL [Flow.node d Kind.word kids rows]) s = some s4 := by
    have hcomp : compileL [Flow.node d Kind.word kids rows] =
        [Op.push, Op.move d, Op.copyRL] ++ compileL kids ++ rowOps rows ++ [Op.ret] := by
      simp only [compileL, QPT2Code.compile, Kind.pre, Kind.post, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append]
    rw [hcomp, execOps_append, execOps_append, execOps_append, e1, Option.bind_some, h2,
      Option.bind_some, exec_rowOps, Option.bind_some]
    simp only [execOps, QPT2Cat.step, st2, s1, Option.bind_some]
    rfl
  exact ⟨s4, hrun, hc, rfl, r2', rfl,
    by show s2.rows ++ rows.map (mkRow s2) = _; rw [ro2, hrr, List.append_assoc], m2, hh2, p2⟩

theorem mem_dset {u plus : Config L} {I : PP.Iv} {x : ℤ} :
    x ∈ dset u plus I ↔ (∃ s : Fin L, u s ≠ plus s ∧ ((s : ℕ) : ℤ) = x) ∧ I.lo ≤ x ∧ x ≤ I.hi := by
  simp only [dset, ne_eq, Finset.pure_def, Finset.bind_def, Finset.sup_singleton_apply,
    Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_and_eq_and]

theorem mem_tgt {S : Finset (Fin L)} {z plus : Config L} {x : ℤ} :
    x ∈ tgt S z plus ↔ ∃ s ∈ S, z s ≠ plus s ∧ ((s : ℕ) : ℤ) = x := by
  rw [tgt, mem_img]
  simp [Finset.mem_filter, and_assoc]

theorem upIn_eq_dset (S : Finset (Fin L)) (z plus : Config L) (I : PP.Iv) (zl : ℤ → Bool)
    (hI : ∀ x : ℤ, I.lo ≤ x → x ≤ I.hi → x ∈ QPBXT.img S ∨ x ∉ QPBXT.img (Finset.univ : Finset (Fin L)))
    (hz : ∀ x : ℤ, I.lo ≤ x → x ≤ I.hi → (zl x = true ↔ x ∈ tgt S z plus)) :
    upIn zl I = dset z plus I := by
  ext x
  rw [mem_dset]
  simp only [upIn, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h1, h2⟩
    obtain ⟨s, -, hs, hx⟩ := mem_tgt.mp ((hz x h1 h2).mp h3)
    exact ⟨s, hs, hx⟩
  · rintro ⟨⟨s, hs, hx⟩, h1, h2⟩
    refine ⟨⟨h1, h2⟩, (hz x h1 h2).mpr (mem_tgt.mpr ?_)⟩
    rcases hI x h1 h2 with hS | hS
    · rw [mem_img] at hS
      obtain ⟨s0, hs0, hx0⟩ := hS
      have : s0 = s := Fin.ext (by exact_mod_cast hx0.trans hx.symm)
      subst this
      exact ⟨s0, hs0, hs, hx⟩
    · exact absurd (by rw [mem_img]; exact ⟨s, Finset.mem_univ _, hx⟩) hS

theorem mtrans_sub (val : KRow → ℝ) (l : List KRow) (h : KRow) (hh : h ∈ mtrans val l) : h ∈ l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · simp [mtrans] at hh
  · by_cases ha : val a = 0 <;> simp_all [mtrans]
  · by_cases ha : val a = 0 <;> by_cases hb : val b = 0 <;> simp_all [mtrans]
  · by_cases ha : val a = 0 <;> by_cases hb : val b = 0 <;> by_cases hc : val c = 0 <;>
      simp_all [mtrans]
    all_goals
      rcases hh with hh | hh | hh
      · simp [hh]
      · simp [hh]
      · rw [hh]; split_ifs <;> simp
  · simpa [mtrans] using hh

theorem slot_cl (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner : ℤ → (ℤ → Bool) → List Flow × (ℤ → Bool)) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hW : W ⊆ QPBXT.img (Finset.univ : Finset (Fin L))) (hCl : Cl L r)
    (hin : ∀ c' r1, Cl L r1 → Cl L (inner c' r1).2) :
    Cl L (slotFlow c r W T T' inner rows).2 := by
  unfold slotFlow
  exact cl_flip (hin _ _ (cl_flip hCl ((chargeOf_sub r W T).trans hW)))
    ((chargeOf_sub _ W T').trans hW)

section Fl
variable (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- The kept rows of the node of a unary kind. -/
def ownRows : UKind L → Config L → Config L → List KRow
  | .shell σ _ _ _ _, z, z' => (mtrans val (krows σ plusAt z z')).filter (keep σ)
  | _, _, _ => []

theorem keptRowsOf_un (k : UKind L) (S : Finset (Fin L)) (z z' : Config L) (a : LEx L) :
    keptRowsOf plusAt val keep (.un k S z z' a) =
      keptRowsOf plusAt val keep a ++ ownRows plusAt val keep k z z' := by
  cases k <;> simp only [keptRowsOf, shellRows, ownRows, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

theorem flatMap_flatten' {α β : Type} (ls : List (List α)) (f : α → List β) :
    ls.flatten.flatMap f = (ls.map fun l => l.flatMap f).flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [List.flatMap_append, ih]

theorem keptRowsOf_word (c : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L) (a0 : LEx L) (m : ℕ)
    (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L) (as : Fin m → LEx L) :
    keptRowsOf plusAt val keep (.word c S0 z0 z0' a0 m S z z' as) =
      keptRowsOf plusAt val keep a0 ++
        ((List.finRange m).map fun k => keptRowsOf plusAt val keep (as k)).flatten := by
  unfold keptRowsOf
  simp only [shellRows, List.flatMap_append]
  congr 1
  rw [flatMap_flatten', List.ofFn_eq_map, List.map_map]
  rfl

theorem shell_rows (σ : SInfo L) (hσ : WOK σ) (z z' : Config L) (r r2 : ℤ → Bool)
    (hr : Cl L r) (hr2 : Cl L r2) (s : MSt) (c' : ℤ) (hs1 : s.cur = c')
    (hs2 : s.zl = flipSet r (chargeOf r (img σ.S) (tgt σ.S z (plusAt σ.clock))))
    (hs3 : s.zr = flipSet r2 (chargeOf r2 (img σ.S) (tgt σ.S z' (plusAt σ.clock)))) :
    (((mtrans val (krows σ plusAt z z')).filter (keep σ)).map
        fun h => (h.t, h.I.lo - c', (h.I.hi - h.I.lo).toNat)).map (mkRow s) =
      (mtrans val (krows σ plusAt z z')).filter (keep σ) := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ((mtrans val (krows σ plusAt z z')).filter (keep σ))]
  apply List.map_congr_left
  intro h hh
  have hh1 : h ∈ krows σ plusAt z z' := mtrans_sub val _ h (List.mem_filter.mp hh).1
  simp only [krows, List.mem_map] at hh1
  obtain ⟨I, hI, rfl⟩ := hh1
  have hIv : mkIv s.cur (I.lo - c', (I.hi - I.lo).toNat) = I := by
    rw [hs1]; exact mkIv_relIv c' I
  have hI' := hσ I hI
  have hl : upIn s.zl I = dset z (plusAt σ.clock) I := by
    refine upIn_eq_dset σ.S z _ I _ (hI') ?_
    intro x h1 h2
    rw [hs2, flip_chargeOf _ _ _ (tgt_sub _ _ _) x
      ((hI' x h1 h2).imp_right (fun h => hr x h))]
    simp
  have hr' : upIn s.zr I = dset z' (plusAt σ.clock) I := by
    refine upIn_eq_dset σ.S z' _ I _ (hI') ?_
    intro x h1 h2
    rw [hs3, flip_chargeOf _ _ _ (tgt_sub _ _ _) x
      ((hI' x h1 h2).imp_right (fun h => hr2 x h))]
    simp
  simp only [Function.comp_apply, mkRow, hIv, hl, hr', id]

end Fl

end Machine

/-! ## Part 4: history rows -/

theorem rows_histOps (piv : PX.FH.BirthRec → Bool) :
    ∀ (H : List PX.FH.BirthRec) (c : ℤ) (s s' : MSt), execOps (histOps piv c H) s = some s' →
      s'.rows = s.rows
  | [], c, s, s', h => by
      simp only [histOps, execOps, Option.some.injEq] at h
      subst h; rfl
  | r :: rs, c, s, s', h => by
      simp only [histOps, execOps, QPT2Cat.step, Option.bind_some] at h
      have := rows_histOps piv rs _ _ _ h
      exact this

end QPBXR1
