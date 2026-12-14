import imbrie.LR7bAux
import imbrie.QULeAsg
import imbrie.I1RLDefs
import imbrie.I1JPass
import imbrie.QPConstExGeom
import imbrie.QXFinal3
import imbrie.QPT1Def
import imbrie.LR6bAux
import imbrie.LR3eAux
import imbrie.LR4Aux
import imbrie.LR5Aux
import imbrie.LR6aAux

/-! # QULkDiam · every atom has bounded diameter along the formal run, hence along the completed run

Worker QULk, round of 2026-12-07 20:00; log `QU_LK_log.md` §2. Target: the reach `AllClos (Km k) (Kg k)`
of QULf's assembly (`QULfAsm.WitClockRest.reach`) and the formal side of `QPLR.CClock` (`nearF`, `asup'`,
`clos'`), at the families of `QULkBox`.

LR's `posDiam_run` bounds the POSITIVE atoms of the formal run `LR.fRun` at an `FH.Adm` history
(`MInv`: every booked cell meets `I⁰`, `|I⁰| ≤ C_ph a`; cells of at most `max 1 ⌊G a⌋` sites). `AllClos`
reads every atom. This file adds the two missing kinds:

* `KindInv mt Y`: a bare atom's booked cells meet its sites; a table is booked on ONE cell, which meets
  its core, an interval of at most `mt` sites;
* carried by the start (`kindInv_fstartY`: bare atoms are booked on the cells meeting their sites, no
  table), the pass (`kindInv_cpass`: old atoms unchanged, new atoms positive) and the strong step
  (`kindInv_opData`: rebooking onto a coarser partition; a new table `(clip B, {cellOf (min clip B)})`,
  `|clip B| ≤ |S| ≤ ⌊G a_j⌋` by (A5) of `FH.Adm`, `newCore_card`), hence along `fRun`
  (`minv_kind_run`);
* **`allDiam_of`**: `MInv` + `KindInv` + cells of at most `m` sites give `AllDiam (⌈C_ph g⌉ + 2m)`
  (positive atoms by LR4, bare atoms `≤ 1 + 2m`, tables `≤ 2m`); **`allDiam_fRun`**: along `fRun` at an
  `FH.Adm` history, `AllDiam (s.c · s.a j)` under `LRParHyp` (the bound of `posDiam_run`, now for every
  atom);
* `allDiam_of_rIso`: a renaming of rosters (`I1QRel.RIso`) carries `AllDiam`; with QULe's
  `sameRoster_wit` the bound passes to the witness's COMPLETED run (`allDiam_wit`);
* at `F3`: `sT` (the script `C_inv = 210`, `K_cmp = 404`, `s.c = 617`), **`lrParHyp_F3`**
  (`LRParHyp` at the family's window, for every sample), `allDiam_wit` (`AllDiam (617 a_{k+1})` of the
  witness's formal and completed states at every clock). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULk

open MBL ImbrieModel PX PX.PW PX.FH I1RLDefs I1JPass PX.LR
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The kind clauses -/

/-- **The kind clauses of the diameter invariant** (positive atoms are `LR.MInv`'s): every booked
cell of a bare atom meets its sites; a table is booked on one cell, which meets its core, an interval
of at most `mt` sites. -/
structure KindInv (mt : ℕ) (Y : GState L) : Prop where
  bare : ∀ j src, (Y.st.atom j).kind = .bare src → ∀ c ∈ (Y.st.atom j).book,
    (Y.st.part.cell c ∩ bareSites src).Nonempty
  tab : ∀ j K ρ, (Y.st.atom j).kind = .table K ρ → PKOutputs.IsInterval K ∧ K.card ≤ mt ∧
    ∃ c, (Y.st.atom j).book = {c} ∧ (Y.st.part.cell c ∩ K).Nonempty

/-- **The canonical start**: bare atoms are booked on the cells meeting their sites; no table. -/
theorem kindInv_fstartY (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) (mt : ℕ) : KindInv mt (FC.fstartY P n μ ω o L plus) := by
  refine ⟨?_, ?_⟩
  · rintro (b | i) src hk c hc
    · change AtomKind.bare b = AtomKind.bare src at hk
      cases hk
      exact (Finset.mem_filter.1 hc).2
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (b | i) K ρ hk
    · change AtomKind.bare b = AtomKind.table K ρ at hk
      cases hk
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
      cases hk

/-- **The pass keeps `KindInv`** (any refusal): old atoms keep kind, booking and partition, new atoms
are positive. -/
theorem kindInv_cpass (P : Params) (Y : GState L) (lng : Y.st.ord.idx → Prop) {mt : ℕ}
    (h : KindInv mt Y) : KindInv mt (cpass P Y lng) := by
  refine ⟨?_, ?_⟩
  · rintro (j | i) src hk c hc
    · exact h.bare j src hk c hc
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | i) K ρ hk
    · exact h.tab j K ρ hk
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
      cases hk

/-! ## 2. The strong step -/

theorem clip_interval (I : PP.Iv) : PKOutputs.IsInterval (RS.clip L I) := by
  intro x y z hx hy hxz hzy
  rw [RS.mem_clip] at hx hy ⊢
  have h1 : (x.val : ℤ) ≤ z.val := by exact_mod_cast (show x.val ≤ z.val from hxz)
  have h2 : (z.val : ℤ) ≤ y.val := by exact_mod_cast (show z.val ≤ y.val from hzy)
  omega

theorem card_clip_le (I : PP.Iv) : (RS.clip L I).card ≤ I.len := by
  by_cases hne : (RS.clip L I).Nonempty
  · have hsub : RS.clip L I ⊆ Finset.Icc ((RS.clip L I).min' hne) ((RS.clip L I).max' hne) :=
      fun z hz => Finset.mem_Icc.2 ⟨Finset.min'_le _ _ hz, Finset.le_max' _ _ hz⟩
    have h1 := Finset.card_le_card hsub
    rw [Fin.card_Icc] at h1
    have ha := RS.mem_clip.1 (Finset.min'_mem _ hne)
    have hb := RS.mem_clip.1 (Finset.max'_mem _ hne)
    have hl : I.len = (I.hi - I.lo + 1).toNat := rfl
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp

theorem len_le_of_sub {I J : PP.Iv} (h : I.Sub J) : I.len ≤ J.len := by
  have h1 : I.len = (I.hi - I.lo + 1).toNat := rfl
  have h2 : J.len = (J.hi - J.lo + 1).toNat := rfl
  obtain ⟨ha, hb⟩ := h
  omega

/-- A commit of clock `j` is the triple of a record of `H` of clock `j`. -/
theorem trip_mem {H : FH.Hist} {j : ℕ} (τ : OTIdx (L := L) (H.trips j)) :
    ∃ r ∈ H, r.k = j ∧ (H.trips j).get τ.1 = r.trip := by
  have hm : (H.trips j).get τ.1 ∈ H.trips j := List.get_mem _ _
  unfold Hist.trips at hm
  obtain ⟨r, hr, he⟩ := List.mem_map.1 hm
  rw [Hist.clock, List.mem_filter] at hr
  exact ⟨r, hr.1, of_decide_eq_true hr.2, he.symm⟩

/-- **The core of a new table of clock `j` has at most `⌊G a_j⌋` sites** ((A5) of `FH.Adm`). -/
theorem newCore_card {F : FPar} {guard : ℕ → PP.Iv → PP.Iv} {hard : ℕ → PP.Iv → Bool} {H : FH.Hist}
    (hA : Adm F guard hard CC.empty H) {j : ℕ} (τ : OTIdx (L := L) (H.trips j)) :
    (RS.clip L (oB τ)).card ≤ F.gl (F.a j) := by
  obtain ⟨r, hr, hk, he⟩ := trip_mem τ
  have hB : oB τ = r.B := by
    unfold oB
    rw [he]
    rfl
  have hR := hA.recs r hr
  rw [hB]
  calc (RS.clip L r.B).card ≤ r.B.len := card_clip_le _
    _ ≤ r.S.len := len_le_of_sub hR.BS
    _ ≤ F.gl (F.a r.k) := hR.glen
    _ = F.gl (F.a j) := by rw [hk]

section Step
variable (P : Params) (D : RS.Diag L) (Z : GState L) (bs : List (PP.Iv × PP.Iv × PP.Iv)) (x : CC)
  (R' : PP.Reg)

/-- **The strong step keeps `KindInv`** when the old partition refines the new one: unassigned atoms
are rebooked (a booked coarse cell contains a fine booked cell), a new table is booked on the cell of
the first site of its core. -/
theorem kindInv_opData (hco : Z.st.part.Refines (oPart (L := L) x)) {mt mt' : ℕ} (hZ : KindInv mt Z)
    (hmt : mt ≤ mt') (hnew : ∀ τ : OTIdx (L := L) bs, (RS.clip L (oB τ)).card ≤ mt') :
    KindInv mt' (stripW (GData.out (opData P D Z bs x R'))) := by
  refine ⟨?_, ?_⟩
  · rintro (j | τ) src hk c' hc'
    · have hk' : (Z.st.atom j.1).kind = .bare src := hk
      have hc'' : c' ∈ Z.st.part.rebook (oPart (L := L) x) (Z.st.atom j.1).book := hc'
      obtain ⟨c, hcb, hcs⟩ := (Z.st.part.mem_rebook_iff hco).1 hc''
      obtain ⟨z, hz⟩ := hZ.bare j.1 src hk' c hcb
      rw [Finset.mem_inter] at hz
      exact ⟨z, Finset.mem_inter.2 ⟨hcs hz.1, hz.2⟩⟩
    · change AtomKind.table _ _ = AtomKind.bare src at hk
      cases hk
  · rintro (j | τ) K ρ hk
    · have hk' : (Z.st.atom j.1).kind = .table K ρ := hk
      obtain ⟨hI, hc, c, hb, hz⟩ := hZ.tab j.1 K ρ hk'
      obtain ⟨c', hcc⟩ := hco c
      refine ⟨hI, hc.trans hmt, c', ?_, ?_⟩
      · show Z.st.part.rebook (oPart (L := L) x) (Z.st.atom j.1).book = {c'}
        rw [hb]
        refine Z.st.part.rebook_eq_singleton (Finset.singleton_nonempty c) ?_
        intro y hy
        rw [Partition.mem_phys, Finset.mem_singleton] at hy
        have hy' : y ∈ Z.st.part.cell c := by
          rw [← hy]
          exact Z.st.part.mem_cellOf y
        exact hcc hy'
      · obtain ⟨z, hz⟩ := hz
        rw [Finset.mem_inter] at hz
        exact ⟨z, Finset.mem_inter.2 ⟨hcc hz.1, hz.2⟩⟩
    · change AtomKind.table (RS.clip L (oB τ)) _ = AtomKind.table K ρ at hk
      injection hk with hK hρ
      subst hK
      refine ⟨clip_interval _, hnew τ, oCell bs x τ, rfl, ?_⟩
      exact ⟨(RS.clip L (oB τ)).min' τ.2,
        Finset.mem_inter.2 ⟨(oPart (L := L) x).mem_cellOf _, Finset.min'_mem _ _⟩⟩

end Step

/-! ## 3. Along the canonical formal run -/

/-- **`KindInv` along `LR.fRun` at an `FH.Adm` history**, with the cell bound of LR5 as table bound. -/
theorem minv_kind_run {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ}
    {K : Count.Consts} {s : I1XScript.Sch} (hp : LRParHyp P par n C θ0 β' K s) (D : RS.Diag L)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} (hA : Adm (FPar.ofReg par) guard hard CC.empty H) :
    ∀ j, KindInv (max 1 ((FPar.ofReg par).gl ((FPar.ofReg par).a j))) (fRun P D par n μ ω o plus H j)
  | 0 => kindInv_fstartY P n μ ω o plus _
  | j + 1 => by
    have ih := minv_kind_run hp D μ ω o plus hA j
    obtain ⟨-, hpart, -⟩ := minv_run_core hp D μ ω o plus hA j
    have hco : (gpassF P (fRun P D par n μ ω o plus H j)).st.part.Refines
        (oPart (L := L) (fRegFrom (FPar.ofReg par).a CC.empty H (j + 1))) := by
      show (fRun P D par n μ ω o plus H j).st.part.Refines _
      rw [hpart]
      exact oPart_refines hA hp.amono hp.hsep j
    have hgl : (FPar.ofReg par).gl ((FPar.ofReg par).a j) ≤
        (FPar.ofReg par).gl ((FPar.ofReg par).a (j + 1)) :=
      gl_ofReg_mono par (hp.amono (Nat.le_succ j))
    exact kindInv_opData P D _ _ _ _ hco (kindInv_cpass P _ _ ih) (max_le_max le_rfl hgl)
      (fun τ => (newCore_card hA τ).trans (hgl.trans (le_max_right _ _)))

/-! ## 4. The diameter of every atom -/

theorem bare_span {src : Fin L ⊕ Fin (L + 1)} {a b : Fin L} (ha : a ∈ bareSites src)
    (hb : b ∈ bareSites src) : b.val ≤ a.val + 1 := by
  rcases src with i | k
  · simp only [bareSites, Finset.mem_singleton] at ha hb
    subst ha hb
    omega
  · simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    omega

/-- **Every atom has diameter at most `⌈C_ph g⌉ + 2m`** from `MInv` at `g`, `KindInv` at `mt ≤ m` and
cells of at most `m` sites (positive atoms: LR4; bare atoms: `1 + 2m`; tables: `2m`). -/
theorem allDiam_of {P : Params} {g m mt : ℕ} {Y : GState L} (hM : MInv P g Y) (hK : KindInv mt Y)
    (hm : ∀ c, (Y.st.part.cell c).card ≤ m) (hmt : mt ≤ m) (hC : 1 ≤ ⌈P.Cph * (g : ℝ)⌉₊) :
    QLPass.AllDiam (⌈P.Cph * (g : ℝ)⌉₊ + 2 * m) Y := by
  intro j x hx y hy
  rcases hk : (Y.st.atom j).kind with src | ⟨p, x0, α, I0⟩ | ⟨K, ρ⟩
  · -- a bare atom: every site of its support is within `m` of one of its (at most two) sites
    have key : ∀ u ∈ aSupp Y j, ∃ z ∈ bareSites src, z.val ≤ u.val + m ∧ u.val ≤ z.val + m := by
      intro u hu
      simp only [aSupp, Finset.mem_union, kindSupp, hk] at hu
      rcases hu with hu | hu
      · rw [Partition.mem_phys] at hu
        obtain ⟨z, hz⟩ := hK.bare j src hk _ hu
        rw [Finset.mem_inter] at hz
        have hcm := hm (Y.st.part.cellOf u)
        have h1 := cell_span _ hz.1 (Y.st.part.mem_cellOf u)
        have h2 := cell_span _ (Y.st.part.mem_cellOf u) hz.1
        exact ⟨z, hz.2, by omega, by omega⟩
      · exact ⟨u, hu, by omega, by omega⟩
    obtain ⟨zx, hzx, hx1, hx2⟩ := key x hx
    obtain ⟨zy, hzy, hy1, hy2⟩ := key y hy
    have := bare_span hzx hzy
    omega
  · -- a positive atom: LR4
    exact posDiam_aux hM hm j ⟨p, x0, α, I0, hk⟩ x hx y hy
  · -- a table: its cell and its core share a site
    obtain ⟨hI, hKc, c, hb, z, hz⟩ := hK.tab j K ρ hk
    rw [Finset.mem_inter] at hz
    have hcm := hm c
    have key : ∀ u ∈ aSupp Y j, z.val ≤ u.val + m ∧ u.val ≤ z.val + m := by
      intro u hu
      simp only [aSupp, Finset.mem_union, kindSupp, hk, hb] at hu
      rcases hu with hu | hu
      · rw [Partition.mem_phys, Finset.mem_singleton] at hu
        have hu' : u ∈ Y.st.part.cell c := by
          rw [← hu]
          exact Y.st.part.mem_cellOf u
        have h1 := cell_span _ hz.1 hu'
        have h2 := cell_span _ hu' hz.1
        exact ⟨by omega, by omega⟩
      · have h1 := span_le_card hI hz.2 hu
        have h2 := span_le_card hI hu hz.2
        exact ⟨by omega, by omega⟩
    obtain ⟨hx1, hx2⟩ := key x hx
    obtain ⟨hy1, hy2⟩ := key y hy
    omega

theorem allDiam_mono {r r' : ℕ} {Y : GState L} (h : QLPass.AllDiam r Y) (hr : r ≤ r') :
    QLPass.AllDiam r' Y :=
  fun j x hx y hy => (h j x hx y hy).trans (Nat.add_le_add_left hr _)

theorem posDiam_of_allDiam {r : ℕ} {Y : GState L} (h : QLPass.AllDiam r Y) : I1RPRun.PosDiam r Y :=
  fun j _ x hx y hy => h j x hx y hy

/-- **(R1) for every atom along `LR.fRun` at an `FH.Adm` history**: the bound `s.c · s.a j` of
`LR.posDiam_run`, for bare atoms and tables too (`C_ph a_{1+j} ≥ 1` excludes a degenerate `C_ph`). -/
theorem allDiam_fRun {P : Params} {par : PP.RegParams} {n : Numerics} {C θ0 β' : ℝ}
    {K : Count.Consts} {s : I1XScript.Sch} (hp : LRParHyp P par n C θ0 β' K s) (D : RS.Diag L)
    (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (plus : Config L) {guard : ℕ → PP.Iv → PP.Iv}
    {hard : ℕ → PP.Iv → Bool} {H : FH.Hist} (hA : Adm (FPar.ofReg par) guard hard CC.empty H) (j : ℕ)
    (hC : 1 ≤ ⌈P.Cph * ((P.a (1 + j) : ℕ) : ℝ)⌉₊) :
    QLPass.AllDiam (s.c * s.a j) (fRun P D par n μ ω o plus H j) := by
  obtain ⟨hM, hpart, -⟩ := minv_run_core hp D μ ω o plus hA j
  have hcell : ∀ c, ((fRun P D par n μ ω o plus H j).st.part.cell c).card ≤
      max 1 ((FPar.ofReg par).gl ((FPar.ofReg par).a j)) := by
    rw [hpart]
    exact cellCard_aux hA hp.amono hp.hsep (gl_ofReg_mono par) j
  exact allDiam_mono (allDiam_of hM (minv_kind_run hp D μ ω o plus hA j) hcell le_rfl hC)
    (boxConst_aux hp j)

/-! ## 5. From the formal run to the completed run -/

/-- **A renaming of rosters carries `AllDiam`** (supports are roster data). -/
theorem allDiam_of_rIso {Y Y' : GState L} (e : I1QRel.RIso Y Y') {r : ℕ} (h : QLPass.AllDiam r Y') :
    QLPass.AllDiam r Y := by
  intro j x hx y hy
  rw [← rASupp e j] at hx hy
  exact h (e.ea j) x hx y hy

/-! ## 6. At `F3` -/

open QPConstEx QXFinal3 QPT1Def

/-- **The script of the box schedule at `F3`** with `s.c = C_inv + K_cmp + 3 = 210 + 404 + 3 = 617`
(QULd's F1: any `617 ≤ s.c ≤ 4000`), `s.a j = a_{j+1}`. -/
def sT : I1XScript.Sch := ⟨fun j => aT (j + 1), fun j => by have := aT_ge j; omega, 210, 404⟩

/-- **`LRParHyp` at the window of `F3`**, for every sample, at the script `sT`. -/
theorem lrParHyp_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc) (ω : Disorder) :
    LRParHyp ((F3 P q).Pr γ ω) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc sT := by
  refine ⟨legalRunHyp_withRq _ ω 0 hL, I1HistAdm.ofReg_mono _, I1HistAdm.ofReg_sep _, fun _ => rfl, ?_⟩
  have h1 : ((F3 P q).Pr γ ω).Cph = 183 := rfl
  have h2 : (F3 P q).par.G = 216 := rfl
  rw [h1, h2]
  show ⌈(183 : ℝ)⌉₊ + 2 * ⌈(216 : ℝ)⌉₊ + 2 ≤ 210 + 404 + 3
  norm_num

theorem cph_F3 (P : DisorderLaw) (q : Par) (γ : ℝ) (ω : Disorder) (k : ℕ) :
    1 ≤ ⌈((F3 P q).Pr γ ω).Cph * ((((F3 P q).Pr γ ω).a (1 + k) : ℕ) : ℝ)⌉₊ := by
  have h1 : ((F3 P q).Pr γ ω).Cph = 183 := rfl
  have h2 : ((F3 P q).Pr γ ω).a (1 + k) = aT (1 + k) := rfl
  rw [h1, h2]
  have hpos : (0 : ℝ) < (aT (1 + k) : ℝ) := by exact_mod_cast aT_pos (1 + k)
  exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))

/-- **Every atom of the witness's formal AND completed states has diameter at most `617 a_{k+1}`**,
at every clock `k` of a row witness at `F3` (`LegalRunHyp` only; every `L`). -/
theorem allDiam_wit (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3 P q).P γ) (F3 P q).par ((F3 P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit (F3 P q) par' γ L e r ω H μ j) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3 P q) par' γ ω) ((F3 P q).D L)
        (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k) ∧
      QLPass.AllDiam (617 * aT (k + 1)) (runT (F3 P q) par' γ L ω μ H k).Y := by
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3 P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have h1 : QLPass.AllDiam (sT.c * sT.a k) (fRun ((F3 P q).Pr γ ω) ((F3 P q).D L) (F3 P q).par
      ((F3 P q).n γ) μ ω 0 ((F3 P q).plus L) H k) :=
    allDiam_fRun (lrParHyp_F3 P q γ hL ω) ((F3 P q).D L) μ ω 0 ((F3 P q).plus L) hA k
      (cph_F3 P q γ ω k)
  have h1' : QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3 P q) par' γ ω) ((F3 P q).D L)
      (FC.fstartY ((F3 P q).Pr γ ω) ((F3 P q).n γ) μ ω 0 L ((F3 P q).plus L)) I1Geom.reg0 H k) := h1
  refine ⟨h1', ?_⟩
  obtain ⟨e⟩ := (QULe.sameRoster_wit hL hW k).1
  exact allDiam_of_rIso e h1'

end QULk

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULk
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]
open ImbrieModel PX PX.LR QPConstEx QXFinal3 QPT1Def

set_option linter.unusedSectionVars false in
theorem lrParHyp_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc) (ω : Disorder) :
    LRParHyp ((F3g Crec P q).Pr γ ω) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc sT := by
  refine ⟨legalRunHyp_withRq _ ω 0 hL, I1HistAdm.ofReg_mono _, I1HistAdm.ofReg_sep _, fun _ => rfl, ?_⟩
  have h1 : ((F3g Crec P q).Pr γ ω).Cph = 183 := rfl
  have h2 : (F3g Crec P q).par.G = 216 := rfl
  rw [h1, h2]
  show ⌈(183 : ℝ)⌉₊ + 2 * ⌈(216 : ℝ)⌉₊ + 2 ≤ 210 + 404 + 3
  norm_num

set_option linter.unusedSectionVars false in
theorem cph_F3g (P : DisorderLaw) (q : Par) (γ : ℝ) (ω : Disorder) (k : ℕ) :
    1 ≤ ⌈((F3g Crec P q).Pr γ ω).Cph * ((((F3g Crec P q).Pr γ ω).a (1 + k) : ℕ) : ℝ)⌉₊ := by
  have h1 : ((F3g Crec P q).Pr γ ω).Cph = 183 := rfl
  have h2 : ((F3g Crec P q).Pr γ ω).a (1 + k) = aT (1 + k) := rfl
  rw [h1, h2]
  have hpos : (0 : ℝ) < (aT (1 + k) : ℝ) := by exact_mod_cast aT_pos (1 + k)
  exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))

theorem allDiam_witg (P : DisorderLaw) (q : Par) {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ}
    {Kc : Count.Consts} (hL : FC.LegalRunHyp ((F3g Crec P q).P γ) (F3g Crec P q).par ((F3g Crec P q).n γ) Cc θ0 β' Kc)
    {L : ℕ} {e : CD.Key} {r : QPT1Price.RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : QPRLT1.RowWit (F3g Crec P q) par' γ L e r ω H μ j) (k : ℕ) :
    QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
        (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H k) ∧
      QLPass.AllDiam (617 * aT (k + 1)) (runT (F3g Crec P q) par' γ L ω μ H k).Y := by
  have hA : PX.FH.Adm (PX.FH.FPar.ofReg (F3g Crec P q).par) _ _ PX.FH.CC.empty H := hW.2.1
  have h1 : QLPass.AllDiam (sT.c * sT.a k) (fRun ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).D L) (F3g Crec P q).par
      ((F3g Crec P q).n γ) μ ω 0 ((F3g Crec P q).plus L) H k) :=
    allDiam_fRun (lrParHyp_F3g P q γ hL ω) ((F3g Crec P q).D L) μ ω 0 ((F3g Crec P q).plus L) hA k
      (cph_F3g (Crec := Crec) P q γ ω k)
  have h1' : QLPass.AllDiam (617 * aT (k + 1)) (QPLR.fZ (WT (F3g Crec P q) par' γ ω) ((F3g Crec P q).D L)
      (FC.fstartY ((F3g Crec P q).Pr γ ω) ((F3g Crec P q).n γ) μ ω 0 L ((F3g Crec P q).plus L)) I1Geom.reg0 H k) := h1
  refine ⟨h1', ?_⟩
  obtain ⟨e⟩ := (QULe.sameRoster_wit hL hW k).1
  exact allDiam_of_rIso e h1'

end QULk
