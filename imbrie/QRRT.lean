import imbrie.QRR4FRead
import imbrie.QRS5ZAsm
import imbrie.QRS5Step
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUGCbStmt
import imbrie.QUGCeZone
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.QUO2aRun

/-! # QRRT · truth check of `QRR4F.RingInertTR`: it holds, exactly, by S5's zone locality

Round of 2026-12-09, requested by Michael. Log: `imbrie/QR_RT_log.md`. New file; nothing upstream edited.

**Verdict.** `RingInertTR` is a SAME-INPUT statement (both sides at `y = dil S u x`): the own run and the
intermediate run `ringFrz … x y` differ only at the RING births (frames of `x` instead of `y`). The table
remainder is `remR = FeR − lamD − highPos` (`QRD8.remR`), and each of the three terms is a read of the zone:
* `FeR`: S5 already proves it (`QRS5.feR_eq_zoneR_loc`): every atom meeting the changed sites lies in the
  final zone box (`QRS5.winClos_clos`, THE COUNT: ring cells are `≥ 12 a_K` cells of the final partition from
  the changed sites, atoms span `< 3 a_K`). The readers' tables are such atoms; so a reader whose table
  contributes to `remR` has no ring birth in its read set. The R4F worry (a gapless ring birth inside a
  reader's region) is excluded by the count, not by a smallness argument;
* `highPos`: `QRS5.hp_eq_zoneR_loc` (this is `RingInertHP`);
* `lamD`: the eigenvalue difference of the CORE's birth matrix at clock `k`; the core's guard lies in one cell
  of the final partition and meets the changed sites, so it lies in `Kz (k+1)`, where the two runs have the
  same birth matrix (`birthOp_eq_zoneR_loc`, the in-run variant of `QRS5.testedBirthOp_eq_zoneR`).

So `RingInertTR` asks nothing beyond `RingInertHP`'s inputs (`ZoneInTR` of the pair, resp. `ProvIn`), plus
two static facts of the core (independent of the point and of the providers: `hk`, `hmeet`).

* `Kz_anti`, **`birthOp_eq_zoneR_loc`**, **`core_in_Kz`**, **`lamD_eq_zoneR_loc`**, **`remR_eq_zoneR_loc`**;
* **`ringInertTR_of_zoneR`** (generic `F`, from `ZoneInTR`), **`ringInertTR_F3Z`** (at `F3`, from `ZoneInTR`),
  **`ringInertTR_F3`** (at `F3`, from `QRS5Z.ProvIn` of the pair: the same input as `QRS5Z.ringInertHP_F3`);
* **`coreRowRad_F3'`**: `QRR4F.coreRowRad_F3` with BOTH ring halves (`hring`, `hringT`) discharged from one
  `ProvIn` input.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel PX.PW PX.RS

namespace QRRT

open PX.FC I1OpStep I1OpRun QUO2aRun QRS5
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUGCbStmt QUGCeZone
open ImbrieModel.SLPolar

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}

/-! ## 1. Zone boxes and the core's birth matrix -/

/-- The zone boxes shrink with the clock. -/
theorem Kz_anti {r : RowKey} {y : coords e → ℝ} {j j' : ℕ} (h : j ≤ j') :
    Kz F par' γ L e r y j' ⊆ Kz F par' γ L e r y j := by
  induction j', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ j' _ ih => exact (Kz_succ_sub j').trans ih

/-- **The birth matrices of the two runs agree in the zone, in-run tested providers** (the `_loc` variant of
`QRS5.testedBirthOp_eq_zoneR`: both runs take their tested rotations from ONE local provider `R0`). -/
theorem birthOp_eq_zoneR_loc {r : RowKey} {y : coords e → ℝ} {R1 R2 R0 : Prov L} {cn : TabMode}
    (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r y R1 R2 cn) {j : ℕ} (hj : j < jOf F.par e)
    {c : PP.Iv × PP.Iv × PP.Iv} (hc : c ∈ (decH r.1).trips j) (hB : (clip L c.2.1).Nonempty)
    (hS : clip L c.2.2 ⊆ Kz F par' γ L e r y (j + 1)) :
    birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R2 cn y j)) c.1 c.2.1 =
      birthOp (WT F par' γ (ofBox e y)).P
        (wPassC par' (WT F par' γ (ofBox e y)) (runR F par' γ L e r R1 cn y j)) c.1 c.2.1 := by
  have hrun := runTZ_of_zone Z fun j hj hloc c ht hB hS => by
    rw [(hT j c ht _).1, (hT j c ht _).2]
    exact agree_of_local hloc (Z.clock j hj).gs (Z.clock j hj).gs' hR0 j ht.1 hB hS
  have hc' := hrun.clock j hj
  have hloc := locEq_zoneR_loc hR0 hT Z j hj.le
  obtain ⟨ev, hv⟩ := QPLR.locEq_trans (QUZ.C.passLocZ (hrun.mK j) hc'.pass hloc) hc'.lg'.symm
  have hbq := QPGLoc.b_eq_of (P := (WT F par' γ (ofBox e y)).P) (P' := (WT F par' γ (ofBox e y)).P)
    rfl ev.k_eq
  exact QPGLoc.birthOp_eq ev hv hbq (QPRLV2.AsgIn.mono ((Z.clock j hj).gs.asg c hc hB hS) hS)
    (QPRLV2.AsgIn.mono ((Z.clock j hj).gs'.asg c hc hB hS) hS)

/-- **The core's guard lies in the zone box `Kz (k+1)`**: it lies in one cell of the final partition
(`ZoneInTR.guards`) and meets the changed sites, which lie in `Kz jOf ⊆ Kz (k+1)` (`QRS5.chg_sub_Kz`). -/
theorem core_in_Kz (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 : Prov L}
    {cn : TabMode} (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn) {k : ℕ} (hk : k < jOf F.par e)
    {c : PP.Iv × PP.Iv × PP.Iv} (hcm : c ∈ (decH r.1.1).trips k)
    (hmeet : (chg (L := L) r.1 ∩ clip L c.2.2).Nonempty) :
    clip L c.2.2 ⊆ Kz F par' γ L e r.1 y (k + 1) := by
  obtain ⟨f, hf⟩ := Z.guards k hk c hcm
  have hchg := chg_sub_Kz hc hne hy hcount hpos Z.pcoh Z.disj Z.bookF Z.guards
  obtain ⟨z, hz⟩ := hmeet
  rw [Finset.mem_inter] at hz
  have hzK : z ∈ Kz F par' γ L e r.1 y (k + 1) := Kz_anti (by omega) (hchg hz.1)
  exact sub_boxZ_of_cell hf ⟨z, Finset.mem_inter.2 ⟨hz.2, hzK⟩⟩

/-! ## 2. The three reads of the table remainder -/

/-- **The core's eigenvalue difference agrees** between the two runs (in-run tested providers, `ZoneInTR`,
the core's guard meeting the changed sites). -/
theorem lamD_eq_zoneR_loc (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1)) {R1 R2 R0 : Prov L}
    {cn : TabMode} (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, R1 j q Z = R0 j q Z ∧ R2 j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r.1 y R1 R2 cn) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty) :
    QUCore.lamD F par' γ L e r.1 R1 cn y k τ₀ = QUCore.lamD F par' γ L e r.1 R2 cn y k τ₀ := by
  have hcm : (birthsAt (decH r.1.1) k).get τ₀.1 ∈ (decH r.1.1).trips k := List.get_mem _ _
  have hb : birthOp (F.Pr γ (ofBox e y)) (QCRem.zR F par' γ L e r.1 R1 cn y k)
        ((birthsAt (decH r.1.1) k).get τ₀.1).1 ((birthsAt (decH r.1.1) k).get τ₀.1).2.1 =
      birthOp (F.Pr γ (ofBox e y)) (QCRem.zR F par' γ L e r.1 R2 cn y k)
        ((birthsAt (decH r.1.1) k).get τ₀.1).1 ((birthsAt (decH r.1.1) k).get τ₀.1).2.1 :=
    (birthOp_eq_zoneR_loc hR0 hT Z hk hcm τ₀.2
      (core_in_Kz hc hne hy hcount hpos Z hk hcm hmeet)).symm
  unfold QUCore.lamD QCRem.lamR
  simp only [QUCore.datOf]
  rw [hb]

/-- **The table remainder agrees** between two provider runs at the same input (`FeR`, `lamD`, `highPos`
each a zone read). -/
theorem remR_eq_zoneR_loc (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) {y : coords e → ℝ} (hy : y ∈ Dr'' F par' γ L e n r)
    (hcount : CountOK F γ e y) (hpos : 0 < aR F γ e y (jOf F.par e + 1))
    {Q1 Q2 : (coords e → ℝ) → Prov L} {R0 : Prov L}
    {cn : TabMode} (hR0 : LocalProv (WT F par' γ (ofBox e y)).P R0)
    (hT : ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, Q1 y j q Z = R0 j q Z ∧ Q2 y j q Z = R0 j q Z)
    (Z : ZoneInTR F par' γ L e r.1 y (Q1 y) (Q2 y) cn) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (m₁ : (coords e → ℝ) → ℕ) :
    QRD8.remR F par' γ L e r.1 Q1 cn τ₀ m₁ y = QRD8.remR F par' γ L e r.1 Q2 cn τ₀ m₁ y := by
  unfold QRD8.remR
  rw [feR_eq_zoneR_loc hc hne hy hcount hpos hR0 hT Z,
    lamD_eq_zoneR_loc hc hne hy hcount hpos hR0 hT Z hk τ₀ hmeet,
    hp_eq_zoneR_loc hc hne hy hcount hpos hR0 hT Z (m₁ y)]

/-! ## 3. `RingInertTR` -/

/-- **`QRR4F.RingInertTR` from the zone-relative hypotheses** (the inputs of `QRS5.ringInertHP_of_zoneR`, plus
the two static core facts `hk`, `hmeet`). -/
theorem ringInertTR_of_zoneR (hc : QPDRO1.ClockStmt F γ) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' F par' γ L e n r).Nonempty) (T : Bix → Prop) (D : Set (coords e → ℝ))
    (hD : D ⊆ Dr'' F par' γ L e n r) (S : Finset (coords e)) (Rx : (coords e → ℝ) → Prov L)
    (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) {k : ℕ} (hk : k < jOf F.par e)
    (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hcount : ∀ y ∈ D, CountOK F γ e y) (hpos : ∀ y ∈ D, 0 < aR F γ e y (jOf F.par e + 1))
    (hTT : ∀ y ∈ D, ∀ j q, Tested F γ L e r.1 y j q → T (j, q))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT F par' γ (ofBox e y)).P R0 ∧
      ∀ j q, Tested F γ L e r.1 y j q → ∀ Z : GState L, Rx y j q Z = R0 j q Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR F par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz F par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QRR4F.RingInertTR F par' γ L e r.1 T D S Rx cn τ₀ m₁ := by
  intro x hx u hu hux
  obtain ⟨R0, hR0, hR⟩ := hloc _ hux
  exact remR_eq_zoneR_loc (Q1 := Rx) (Q2 := fun _ => QPD8b.ringFrz F par' γ L e r.1 T Rx cn x (dil S u x))
    hc hne (hD hux) (hcount _ hux) (hpos _ hux) hR0
    (fun j q ht Z => ⟨hR j q ht Z, by
      show QPD8b.ringFrz F par' γ L e r.1 T Rx cn x (dil S u x) j q Z = R0 j q Z
      unfold QPD8b.ringFrz mixProv
      simp only [hTT _ hux j q ht, ↓reduceIte]
      exact hR j q ht Z⟩) (hz x hx u hu hux) hk τ₀ hmeet m₁

/-- **`QRR4F.RingInertTR` at `F3` from `ZoneInTR`** of the pairs. -/
theorem ringInertTR_F3Z (P : DisorderLaw) (q : QXFinal3.Par) {n : ℕ} {r : RowKey''}
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3 P q).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ZoneInTR (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x))
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QRR4F.RingInertTR (QXFinal3.F3 P q) par' γ L e r.1 T D S Rx cn τ₀ m₁ :=
  ringInertTR_of_zoneR (QPDRO1.clockStmt_F3 P q γ) hne T D hD S Rx cn m₁ hk τ₀ hmeet
    (fun y _ => count_F3 P q γ e y) (fun y _ => aR_pos_F3 P q γ e y _) hTT hloc hz

/-- **`QRR4F.RingInertTR` at `F3` from `QRS5Z.ProvIn`** of the pair of providers at the points of `D`: the
same input as `QRS5Z.ringInertHP_F3`. -/
theorem ringInertTR_F3 (P : DisorderLaw) (q : QXFinal3.Par) (hγ : (QXFinal3.F3 P q).InRange γ) {n : ℕ}
    {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty) (T : Bix → Prop)
    (D : Set (coords e → ℝ)) (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r) (S : Finset (coords e))
    (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) (m₁ : (coords e → ℝ) → ℕ) {k : ℕ}
    (hk : k < jOf (QXFinal3.F3 P q).par e) (τ₀ : TIx L (birthsAt (decH r.1.1) k))
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x) (Rx (dil S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil S u x)) cn) :
    QRR4F.RingInertTR (QXFinal3.F3 P q) par' γ L e r.1 T D S Rx cn τ₀ m₁ :=
  ringInertTR_F3Z P q hne T D hD S Rx cn m₁ hk τ₀ hmeet hTT hloc fun x hx u hu hux =>
    QRS5Z.zoneInTR_F3 P q hγ hne (hD hux) (hres x hx u hu hux).1 (hres x hx u hu hux).2

/-! ## 4. The core row with both ring halves discharged -/

/-- **`coreRowRad_F3'`**: `QRR4F.coreRowRad_F3` with `hring` (`QRS5Z.ringInertHP_F3`) and `hringT`
(`ringInertTR_F3`) discharged from ONE input, `ProvIn` of the pair (own run, intermediate run) at the
points of `D`, plus the static core facts `hk`, `hmeet`. -/
def coreRowRad_F3' {P : DisorderLaw} {q : QXFinal3.Par} {n : ℕ} {r : RowKey''} {D : Set (coords e → ℝ)}
    (M : QUDRBirth.CoreM4 (QXFinal3.F3 P q) γ e n D) (Fx : (coords e → ℝ) → ℝ)
    (T : Bix → Prop) (Rx : (coords e → ℝ) → Prov L) (cn : TabMode) {k : ℕ}
    (τ₀ : TIx L (birthsAt (decH r.1.1) k)) (m₁ : (coords e → ℝ) → ℕ) (βF β₁ β₂ : coords e → ℝ)
    {W ε us : ℝ} {Pf : Bix → ℕ} {φ : Bix → Fin L → ℝ} {I : Finset Bix}
    {d : (coords e → ℝ) → (coords e → ℝ) → Bix → ℝ} {Me : Bix → (coords e → ℝ) → coords e → ℝ}
    {N : Bix → coords e → ℝ} {ρ : Type*} (J : Finset ρ) (ι : ρ → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (a : ∀ j, ι j) (hW : 0 ≤ W) (hε : 0 ≤ ε)
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hne : (rowBase'' (QXFinal3.F3 P q) par' γ L e n r).Nonempty)
    (hD : D ⊆ Dr'' (QXFinal3.F3 P q) par' γ L e n r)
    (hk : k < jOf (QXFinal3.F3 P q).par e)
    (hmeet : (chg (L := L) r.1 ∩ clip L ((birthsAt (decH r.1.1) k).get τ₀.1).2.2).Nonempty)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → T (j, q'))
    (hloc : ∀ y ∈ D, ∃ R0 : Prov L, LocalProv (WT (QXFinal3.F3 P q) par' γ (ofBox e y)).P R0 ∧
      ∀ j q', Tested (QXFinal3.F3 P q) γ L e r.1 y j q' → ∀ Z : GState L, Rx y j q' Z = R0 j q' Z)
    (hres : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil M.S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil M.S u x) (Rx (dil M.S u x)) cn ∧
      QRS5Z.ProvIn (QXFinal3.F3 P q) par' γ L e r.1 (dil M.S u x)
        (QPD8b.ringFrz (QXFinal3.F3 P q) par' γ L e r.1 T Rx cn x (dil M.S u x)) cn)
    (hF : ∀ x ∈ D, Fx x = FeR (QXFinal3.F3 P q) par' γ L e r.1 (Rx x) cn x)
    (hlam : ∀ x ∈ D, QPDR.eigΛ M.K M.ia M.ib x = QUCore.lamD (QXFinal3.F3 P q) par' γ L e r.1 (Rx x) cn x k τ₀)
    (hfro : QRD8.FrozenHP (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn m₁ βF)
    (hinv : QRD8.ItemInvHP (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn W ε us Pf φ I d)
    (hd : ∀ x y, ∀ b ∈ I, 0 ≤ d x y b)
    (hend : QRD8.EndHP D M.S I d Me)
    (hprod : ∀ b ∈ I, ∀ y ∈ D, ∀ c ∈ M.S, 2 * W * ε ^ (us * (Pf b : ℝ)) * Me b y c ≤ N b c)
    (hclos : ∀ c ∈ M.S, βF c + ∑ b ∈ I, N b c ≤ β₁ c)
    (hrep : QRR4F.ReadRep (QXFinal3.F3 P q) par' γ L e r.1 T D M.S Rx cn τ₀ m₁ β₂ J ι a)
    (β_nonneg : ∀ c ∈ M.S, 0 ≤ β₁ c + β₂ c)
    (budget : ∑ c ∈ M.S, (β₁ c + β₂ c) ≤
      1 / 5 * ((QXFinal3.F3 P q).P γ).ε ^ ((QXFinal3.F3 P q).bp.κB * M.m)) :
    QCPair.CoreRowRad (QXFinal3.F3 P q) γ e n D Fx :=
  QRR4F.coreRowRad_F3 M Fx T Rx cn τ₀ m₁ βF β₁ β₂ J ι a hW hε hF hlam
    (QRS5Z.ringInertHP_F3 P q hγ hne T D hD M.S Rx cn m₁ hTT hloc hres) hfro hinv hd hend hprod hclos
    (ringInertTR_F3 P q hγ hne T D hD M.S Rx cn m₁ hk τ₀ hmeet hTT hloc hres) hrep β_nonneg budget

end QRRT
