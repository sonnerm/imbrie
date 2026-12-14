import imbrie.QXFinal3
import imbrie.QPRun
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YRoster
import imbrie.I1YDefs

/-! # QULnStep0 · no capped shell at step 0 (worker QULn)

Round of 2026-12-07 20:00 (extra worker), Type II root locality; log `QU_LN_log.md`.

`QPT2Cover.CapFail` asks for a selected **noncrowded** principal. At step `j = 0` (PX clock `1`) the state is
the canonical start `I1YDefs.startStY`, whose ordinary records are the prefix's regular records and tail words,
read off the paper's roster `I1YRoster.yRun`: grade = the degree of the roster term, booking = `buf` of its
visit (`I1ZDefs.recR`). Every roster term is built from one-site letters by brackets of JOINING visits
(`rChildren` tests `rJoins`), so its visit has fewer sites than its degree (`yRun_span`, `ordFamR_span`), and
its booking has at most `degree + 2` sites (`book_le_grade_startStY`). With `k_c ≤ 1`, `s = 3`, `β = 39/40`
and `a_1 ≥ 40` (the constants of `F3`), a selected step-0 record of grade `n ≥ 40` is booked on at most
`n + 2 ≤ 3⌊39n/40⌋` cells, hence crowded (`crowded_step0`).

**`noCapFail_step0_F3`**: at `F3 P q` (every cut `FX ρ₀ ε_x`, `noCapFail_step0_FX`), in every volume and at
every sample, **there is no capped shell at step `0`**. So every clause of a Type II statement quantified over
`CapFail … 0 …` is vacuous at `F3`; in particular the hypotheses of `QULgJ0.not_t2Loc_j0`,
`QULgJ0F3.not_t2Loc_j0_F3`, `not_remaining3L_j0` (finding R2 of `QU_LG_log.md`) never hold at `F3`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal

namespace QULn

open MBL ImbrieModel PX PX.SB QPRun I1ZRoster I1ZDefs I1YRoster I1YDefs
open Birth.Geometry (Ival)

variable {L : ℕ}

/-! ## 1. Roster terms: fewer sites than the degree -/

/-- **A roster term whose visit has at most `deg` sites** (`span + 1 ≤ deg`). -/
def SpanLt (x : RT L) : Prop := x.visit.span < x.deg

/-- Every term of the list. -/
def LSpan (xs : List (RT L)) : Prop := ∀ x ∈ xs, SpanLt x

theorem spanLt_leaf (i : Fin L) : SpanLt (rLeaf i) := by
  show (Ival.point ((i.val : ℕ) : ℤ)).span < 1
  exact Nat.one_pos

theorem spanLt_scale (c : ℚ) {x : RT L} (h : SpanLt x) : SpanLt (rScale c x) := h

/-- **A bracket of joining visits**: `|hull| ≤ |I| + |J|`, degrees add. -/
theorem spanLt_bracket {g x : RT L} (hj : rJoins g.visit x.visit = true) (hg : SpanLt g)
    (hx : SpanLt x) : SpanLt (rBracket g x) := by
  simp only [rJoins, decide_eq_true_eq] at hj
  unfold SpanLt at hg hx ⊢
  show (g.visit.hull x.visit).span < g.deg + x.deg
  simp only [Ival.hull, Ival.ofEnds, Ival.hi] at hj ⊢
  omega

theorem lspan_append {xs ys : List (RT L)} (hx : LSpan xs) (hy : LSpan ys) : LSpan (xs ++ ys) := by
  intro z hz
  rcases List.mem_append.mp hz with h | h
  · exact hx z h
  · exact hy z h

theorem lspan_filter {xs : List (RT L)} (p : RT L → Bool) (hx : LSpan xs) : LSpan (xs.filter p) :=
  fun z hz => hx z (List.mem_filter.mp hz).1

theorem lspan_map {xs : List (RT L)} {f : RT L → RT L} (hf : ∀ x, SpanLt x → SpanLt (f x))
    (hx : LSpan xs) : LSpan (xs.map f) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact hf y (hx y hy)

theorem lspan_scale {xs : List (RT L)} (c : ℚ) (hx : LSpan xs) : LSpan (xs.map (rScale c)) :=
  lspan_map (fun _ h => spanLt_scale c h) hx

theorem lspan_diag {xs : List (RT L)} (hx : LSpan xs) : LSpan (xs.map yDiag) :=
  lspan_map (fun _ h => h) hx

theorem lspan_off {xs : List (RT L)} (hx : LSpan xs) : LSpan (xs.map yOff) :=
  lspan_map (fun _ h => h) hx

theorem lspan_children {g : RT L} {xs : List (RT L)} (hg : SpanLt g) (hx : LSpan xs) :
    LSpan (rChildren g xs) := by
  intro z hz
  obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
  split at hz
  · rename_i hj
    obtain rfl := List.mem_singleton.mp hz
    exact spanLt_bracket hj hg (hx y hy)
  · simp at hz

theorem lspan_layer {gs xs : List (RT L)} (hg : LSpan gs) (hx : LSpan xs) (p : ℕ) :
    LSpan (rLayer gs xs p) := by
  induction p with
  | zero => exact hx
  | succ p ih =>
    intro z hz
    obtain ⟨g, hgm, hz⟩ := List.mem_flatMap.mp hz
    exact lspan_children (hg g hgm) ih z hz

theorem lspan_correction {gs off ord : List (RT L)} (hg : LSpan gs) (ho : LSpan off)
    (hr : LSpan ord) (k : ℕ) : LSpan (rCorrection gs off ord k) :=
  lspan_append (lspan_scale _ (lspan_layer hg ho _)) (lspan_scale _ (lspan_layer hg hr _))

/-- Every word of a roster tail. -/
def TSpan : RTail L → Prop
  | .zero => True
  | .series w => ∀ k, LSpan (w k)
  | .rotate gs t => LSpan gs ∧ TSpan t
  | .add t u => TSpan t ∧ TSpan u

/-- The lists and the tail of a roster state. -/
def SSpan (s : RState L) : Prop := LSpan s.diagonal ∧ LSpan s.regular ∧ TSpan s.tail

theorem lspan_rLeaves (L : ℕ) : LSpan (rLeaves L) := by
  intro x hx
  unfold rLeaves at hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact spanLt_leaf i

/-- **Every term of the paper's roster has fewer visit sites than its degree.** -/
theorem yRun_span (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) : SSpan (yRun N mask o L k) := by
  induction k with
  | zero =>
    refine ⟨fun x hx => by simp [yRun, rInitial] at hx, ?_, trivial⟩
    exact lspan_filter _ (lspan_rLeaves L)
  | succ k ih =>
    obtain ⟨hd, hr, ht⟩ := ih
    have hc := lspan_filter (rSelect (k + 1)) hr
    have hn := lspan_filter (fun x => !rSelect (k + 1) x) hr
    have hds := lspan_append hd (lspan_diag hc)
    have hord := lspan_append hds hn
    have hg : LSpan (yGens (k + 1) (yRun N mask o L k)) := lspan_off hc
    refine ⟨hds, lspan_append hn ?_, ⟨hg, ht⟩, fun m => lspan_correction hg (lspan_off hc) hord _⟩
    intro z hz
    obtain ⟨m, -, hz⟩ := List.mem_flatMap.mp hz
    exact lspan_correction hg (lspan_off hc) hord m z hz

/-- Every term of the family. -/
def FSpan (F : RFam L) : Prop := ∀ i, SpanLt (F.term i)

theorem lspan_single {x : RT L} (hx : SpanLt x) : LSpan [x] := by
  intro z hz
  rw [List.mem_singleton] at hz
  rw [hz]
  exact hx

theorem fspan_rotate {gs : List (RT L)} {F : RFam L} (hg : LSpan gs) (hF : FSpan F) :
    FSpan (F.rotate gs) := by
  rintro ⟨i, m, j⟩
  have h := lspan_layer hg (lspan_single (hF i)) m _ (List.get_mem _ j)
  exact h

theorem rTailFam_span {t : RTail L} (ht : TSpan t) : FSpan (rTailFam t) := by
  induction t with
  | zero => exact fun e => e.elim
  | series w => exact fun x => ht x.1 _ (List.get_mem _ _)
  | rotate gs t ih => exact fspan_rotate ht.1 (ih ht.2)
  | add t u iht ihu =>
    rintro (i | i)
    · exact iht ht.1 i
    · exact ihu ht.2 i

/-- **The ordinary family of a roster state** (list and tail words). -/
theorem ordFamR_span {s : RState L} (hs : SSpan s) (i : (ordFamR s).idx) :
    SpanLt ((ordFamR s).term i) := by
  rcases i with i | i
  · exact hs.2.1 _ (List.get_mem _ _)
  · exact rTailFam_span hs.2.2 i

/-! ## 2. The bookings of the start -/

/-- `buf I = I^{±1} ∩ Λ` has at most `|I| + 2` sites. -/
theorem mem_buf {I : Ival} {i : Fin L} (hi : i ∈ (buf I : Finset (Fin L))) :
    I.lo ≤ ((i.val : ℕ) : ℤ) + 1 ∧ ((i.val : ℕ) : ℤ) ≤ I.hi + 1 := by
  rw [buf, Finset.mem_filter] at hi
  exact hi.2

theorem card_buf_le (I : Ival) : (buf I : Finset (Fin L)).card ≤ I.span + 3 := by
  have h : (buf I : Finset (Fin L)).card ≤ (Finset.Icc (I.lo - 1) (I.hi + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun i : Fin L => ((i.val : ℕ) : ℤ)) ?_ ?_
    · intro i hi
      have hi' := mem_buf (Finset.mem_coe.1 hi)
      simp only [Finset.mem_coe, Finset.mem_Icc]
      constructor <;> omega
    · intro a _ b _ hab
      exact Fin.ext (Nat.cast_injective hab)
  rw [Int.card_Icc] at h
  simp only [Ival.hi] at h
  omega

/-- **A record of the canonical start of grade `n` is booked on at most `n + 2` sites.** -/
theorem book_le_grade_startStY (P : Params) (n : Birth.Stage.Numerics) (ω : Disorder) (o : ℤ)
    (plus : Config L) (i : (startStY P n ω o L plus).ord.idx) :
    ((startStY P n ω o L plus).ord.entry i).book.card ≤
      ((startStY P n ω o L plus).ord.entry i).grade + 2 := by
  have hb : ((startStY P n ω o L plus).ord.entry i).book.card ≤
      (ordRT (sOutY P n ω o L) i.1).visit.span + 3 :=
    card_buf_le (L := (Partition.single L).n) (ordRT (sOutY P n ω o L) i.1).visit
  have e2 : ((startStY P n ω o L plus).ord.entry i).grade = (ordRT (sOutY P n ω o L) i.1).deg := rfl
  have hs : SpanLt (ordRT (sOutY P n ω o L) i.1) :=
    ordFamR_span (yRun_span (K P) (mask n ω) o (K P)) i.1.1
  unfold SpanLt at hs
  omega

/-! ## 3. Every selected step-0 principal is crowded; no capped shell at step 0 -/

/-- `n + 2 ≤ 3⌊39n/40⌋` for `n ≥ 40`. -/
theorem crowd_arith (d : ℕ) (hd : 40 ≤ d) : d + 2 ≤ 3 * ⌊(39 / 40 : ℝ) * (d : ℝ)⌋₊ := by
  have hm : (d + 4) / 3 ≤ ⌊(39 / 40 : ℝ) * (d : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h3 : 3 * ((d + 4) / 3) ≤ d + 4 := Nat.mul_div_le (d + 4) 3
    have h3' : (3 : ℝ) * (((d + 4) / 3 : ℕ) : ℝ) ≤ (d : ℝ) + 4 := by exact_mod_cast h3
    have hd' : (40 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  omega

/-- **Every selected principal at step `0` is crowded**, for any rule family with `k_c ≤ 1`, `s = 3`,
`β = 39/40` and `a_1 ≥ 40` (no condition on the volume). -/
theorem crowded_step0 (F : RuleFam) (γ : ℝ) (ω : Disorder) {L : ℕ} (hkc : (F.P γ).kc ≤ 1)
    (hs : (F.P γ).s = 3) (hβ : (F.P γ).β = 39 / 40) (ha : 40 ≤ (F.P γ).a 1)
    (i : (QPT2Cover.St F γ ω L 0).ord.idx) (hi : i ∈ Weak.sel (F.Pr γ ω) (QPT2Cover.St F γ ω L 0)) :
    Weak.Crowded (F.Pr γ ω) (QPT2Cover.St F γ ω L 0) i := by
  have hk : (QPT2Cover.St F γ ω L 0).k = 1 := rfl
  refine ⟨?_, ?_⟩
  · show (F.P γ).kc ≤ ((QPT2Cover.St F γ ω L 0).k : ℕ∞)
    rw [hk]
    exact_mod_cast hkc
  · have hg := PX.ST.sel_grade_ge (F.Pr γ ω) (QPT2Cover.St F γ ω L 0) i hi
    rw [hk] at hg
    have h40 : 40 ≤ ((QPT2Cover.St F γ ω L 0).ord.entry i).grade := ha.trans hg
    have hb : ((QPT2Cover.St F γ ω L 0).ord.entry i).book.card ≤
        ((QPT2Cover.St F γ ω L 0).ord.entry i).grade + 2 :=
      book_le_grade_startStY (F.Pr γ ω) (F.n γ) ω 0 (F.plus L) i
    have hfl := crowd_arith _ h40
    show ((QPT2Cover.St F γ ω L 0).ord.entry i).book.card ≤
      (F.P γ).s * ⌊(F.P γ).β * ((QPT2Cover.St F γ ω L 0).ord.entry i).grade⌋₊
    rw [hs, hβ]
    omega

/-- **No capped shell at step `0`**, for any rule family with the crowding constants of `F3`. -/
theorem noCapFail_step0 (F : RuleFam) (γ : ℝ) (hkc : (F.P γ).kc ≤ 1) (hs : (F.P γ).s = 3)
    (hβ : (F.P γ).β = 39 / 40) (ha : 40 ≤ (F.P γ).a 1) {L : ℕ} (ω : Disorder)
    (i : (QPT2Cover.St F γ ω L 0).ord.idx) (t : ShellIx (QPT2Cover.St F γ ω L 0).aIdx) :
    ¬ QPT2Cover.CapFail F γ L ω 0 i t := by
  rintro ⟨-, -, hi, hnc, -, -⟩
  exact hnc (crowded_step0 F γ ω hkc hs hβ ha i hi)

/-- **No capped shell at step `0`** at every cut of the family T\*. -/
theorem noCapFail_step0_FX (ρ0 : ℝ≥0) (εx : ℝ) (γ : ℝ) {L : ℕ} (ω : Disorder)
    (i : (QPT2Cover.St (QXFinal.FX ρ0 εx) γ ω L 0).ord.idx)
    (t : ShellIx (QPT2Cover.St (QXFinal.FX ρ0 εx) γ ω L 0).aIdx) :
    ¬ QPT2Cover.CapFail (QXFinal.FX ρ0 εx) γ L ω 0 i t :=
  noCapFail_step0 (QXFinal.FX ρ0 εx) γ le_rfl rfl rfl (QPConstEx.aT_ge 0) ω i t

/-- **At the family `F3` of the final assembly: no capped shell at step `0`**, every volume, every sample. -/
theorem noCapFail_step0_F3 (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) {L : ℕ} (ω : Disorder)
    (i : (QPT2Cover.St (QXFinal3.F3 P q) γ ω L 0).ord.idx)
    (t : ShellIx (QPT2Cover.St (QXFinal3.F3 P q) γ ω L 0).aIdx) :
    ¬ QPT2Cover.CapFail (QXFinal3.F3 P q) γ L ω 0 i t :=
  noCapFail_step0_FX P.densityBound (QXFinal3.εX3 P q) γ ω i t

end QULn

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULn
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX

set_option linter.unusedSectionVars false in
theorem noCapFail_step0_F3g (P : DisorderLaw) (q : QXFinal3.Par) (γ : ℝ) {L : ℕ} (ω : Disorder)
    (i : (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L 0).ord.idx)
    (t : ShellIx (QPT2Cover.St (QXFinal3.F3g Crec P q) γ ω L 0).aIdx) :
    ¬ QPT2Cover.CapFail (QXFinal3.F3g Crec P q) γ L ω 0 i t :=
  noCapFail_step0_FX P.densityBound (QXFinal3.εX3g Crec P q) γ ω i t

end QULn
