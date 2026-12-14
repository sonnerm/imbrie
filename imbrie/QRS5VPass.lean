import imbrie.QRS5VKz
import imbrie.QUZp1Wit

/-! # QRS5VPass · the `pass` field of `ProvIn` is a roster statement: one copy for every provider

Round of 2026-12-09, item S5V, prefix `QRS5V`. Log: `imbrie/QR_S5V_log.md`. New file.

`Kz (k+1) ⊆ zonePassR P (cellInt (Kz k) Y.st) Y` reads `Y` only through its partition, the nominal supports
`aSupp` of the atoms, the bookings of the ordinary records and their grades with the clock (`Weak.sel`): all
roster data. A provider run (any provider, any table modes) has the roster of the rule's local run up to
renaming (`QRS5Z.sameRoster_prov_own`). Hence:

* **`zonePassR_rIso`**: `zonePassR` is invariant under a renaming of the roster;
* **`cellInt_rIso`**;
* **`pass_prov`**: the `pass` field of ANY provider run at a row follows from **`PassL`**, the same statement
  for the rule's local run `runLD (F.D L)`. So `pass` is closed for D8's pair AND QUP4's pair by one
  provider-independent leaf (`PassL`, work order W3). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open ImbrieModel PX PX.PW

namespace QRS5V

open I1RLDefs QUO2aRun QPRun QPT1Def QPT1Price QPRLT1 QPRLK
open QUGCbStmt QUGCeZone QUZ

variable {L : ℕ}

section Iso
variable {Y Y' : GState L}

theorem selSet_mem_rIso (P : PX.Params) (e : I1QRel.RIso Y Y') (i : Y.st.ord.idx) :
    e.eo i ∈ Weak.selSet P Y'.st ↔ i ∈ Weak.selSet P Y.st := by
  simp only [Weak.selSet, Set.mem_ofPred_eq, (e.ord_meta i).1, e.k_eq]

theorem selSet_rIso (P : PX.Params) (e : I1QRel.RIso Y Y') :
    Weak.selSet P Y'.st = e.eo '' Weak.selSet P Y.st := by
  ext i'
  obtain ⟨i, rfl⟩ := e.eo.surjective i'
  rw [selSet_mem_rIso P e, e.eo.injective.mem_set_image]

theorem mem_sel_rIso (P : PX.Params) (e : I1QRel.RIso Y Y') (i : Y.st.ord.idx) :
    e.eo i ∈ Weak.sel P Y'.st ↔ i ∈ Weak.sel P Y.st := by
  have hs := selSet_rIso P e
  unfold Weak.sel
  by_cases hf : (Weak.selSet P Y.st).Finite
  · have hf' : (Weak.selSet P Y'.st).Finite := by rw [hs]; exact hf.image _
    simp only [hf, hf', ↓reduceDIte, Set.Finite.mem_toFinset]
    exact selSet_mem_rIso P e i
  · have hf' : ¬ (Weak.selSet P Y'.st).Finite := by
      rw [hs]; exact fun h => hf (Set.Finite.of_finite_image h e.eo.injective.injOn)
    simp only [hf, hf', ↓reduceDIte, Finset.notMem_empty]

/-- **`cellInt` reads only the partition.** -/
theorem cellInt_rIso (e : I1QRel.RIso Y Y') (Z : Finset (Fin L)) : cellInt Z Y'.st = cellInt Z Y.st := by
  unfold cellInt
  rw [e.part_eq]

/-- **`zonePassR` is a roster datum.** -/
theorem zonePassR_rIso (P : PX.Params) (e : I1QRel.RIso Y Y') (Z : Finset (Fin L)) :
    zonePassR P Z Y' = zonePassR P Z Y := by
  ext y
  unfold zonePassR QUSv.zonePass
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hyZ, ha⟩, hr⟩
    refine ⟨⟨hyZ, fun j hj => ?_⟩, fun i hi hout z hz => ?_⟩
    · have := ha (e.ea j) (by rw [rASupp e j]; exact hj)
      rwa [rASupp e j] at this
    · have hi' : e.eo i ∈ Weak.sel P Y'.st := (mem_sel_rIso P e i).2 hi
      have := hr (e.eo i) hi' (by rw [rOrdBook e i]; exact hout) z (by rw [rOrdBook e i]; exact hz)
      exact this
  · rintro ⟨⟨hyZ, ha⟩, hr⟩
    refine ⟨⟨hyZ, fun j' hj => ?_⟩, fun i' hi hout z hz => ?_⟩
    · obtain ⟨j, rfl⟩ := e.ea.surjective j'
      rw [rASupp e j] at hj ⊢
      exact ha j hj
    · obtain ⟨i, rfl⟩ := e.eo.surjective i'
      rw [rOrdBook e i] at hout hz
      exact hr i ((mem_sel_rIso P e i).1 hi) hout z hz

end Iso

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
open QRS5P QRS5Z

/-- **FROZEN (W3). `PassL`: the reach of one pass of the rule's local run in the zone boxes**: at every clock
`k < jOf`, `Kz (k+1)` lies in the zone after the pass of the local run taken at the cellular interior of
`Kz k`. Provider independent. -/
def PassL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) : Prop :=
  ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
    zonePassR (WT F par' γ (ofBox e y)).P
      (cellInt (Kz F par' γ L e r y k) (runLD F par' γ L e r (F.D L) y k).Y.st)
      (runLD F par' γ L e r (F.D L) y k).Y

/-- **`pass` of ANY provider run (any table modes) from `PassL`.** -/
theorem pass_prov {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) (R : Prov L)
    (cn : TabMode) (hP : PassL F par' γ L e r y) :
    ∀ k < jOf F.par e, Kz F par' γ L e r y (k + 1) ⊆
      zonePassR (WT F par' γ (ofBox e y)).P
        (cellInt (Kz F par' γ L e r y k) (runR F par' γ L e r R cn y k).Y.st)
        (runR F par' γ L e r R cn y k).Y := by
  intro k hk
  obtain ⟨e'⟩ := sameRoster_prov_own RR R cn k
  rw [zonePassR_rIso _ e'.symm, cellInt_rIso e'.symm]
  exact hP k hk

end Row

/-! ## The root: D8's `hres` from `PairIn`, `PassL` and the per-provider `reg`, `hg` -/

section Root
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}
open QRS5P QRS5S ImbrieModel.SLPolar

/-- **What stays open per provider** (tables mode `false`): `reg` (W1) and `hg` (W4, W5). -/
structure ProvRG (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (y : coords e → ℝ) (R : Prov L) : Prop where
  reg : ∀ k < jOf F.par e, RegF (runR F par' γ L e r R (fun _ _ => false) y k)
  hg : ∀ k < jOf F.par e, ∀ i, (runR F par' γ L e r R (fun _ _ => false) y k).Y.st.part.phys
      ((runR F par' γ L e r R (fun _ _ => false) y k).Y.st.ord.entry i).book ⊆
        Kz F par' γ L e r y (k + 1) →
    ∀ c ∈ I1WPrim.coreUnits (L := L) (runR F par' γ L e r R (fun _ _ => false) y k).F
        (runR F par' γ L e r R (fun _ _ => false) y k).gt,
      (c.1 ∩ QULocShell.recClos (runR F par' γ L e r R (fun _ _ => false) y k).Y i).Nonempty → c.2 = 1

theorem provRest'_of {r : RowKey} {y : coords e → ℝ} (RR : RowReg F par' γ L e r y) {R : Prov L}
    (hP : PassL F par' γ L e r y) (h : ProvRG F par' γ L e r y R) : ProvRest' F par' γ L e r y R :=
  ⟨h.reg, pass_prov RR R (fun _ _ => false) hP, h.hg⟩

/-- **ROOT (D8). The `hres` input of `QRRR.coreRowRad_F3''` / `QRS5Z.ringInertHP_F3`** at `Rx = ownAt`,
`cn = false`, for any rule family with `LegalRunHyp`, from: `PairIn` and `PassL` at every point of `D`
(provider independent), `ProvRG` (`reg`, `hg`) of the own provider at every point of `D` and of
`ringFrz` at every `dil S u x ∈ D`. -/
theorem hres_D8_root {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' F par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' F par' γ L e n r) (S : Finset (coords e))
    (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested F γ L e r.1 y j q' → T (j, q'))
    (hpair : ∀ y ∈ D, PairIn F par' γ L e r.1 y)
    (hpass : ∀ y ∈ D, PassL F par' γ L e r.1 y)
    (hown : ∀ y ∈ D, ProvRG F par' γ L e r.1 y (ownAt F γ L e y))
    (hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvRG F par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn F par' γ L e r.1 (dil S u x) (ownAt F γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn F par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz F par' γ L e r.1 T (ownAt F γ L e) (fun _ _ => false) x (dil S u x))
          (fun _ _ => false) :=
  hres_D8_gen hL hne hD S T hTT hpair
    (fun y hy => provRest'_of (rowReg hL hne (hD hy)) (hpass y hy) (hown y hy))
    (fun x hx u hu hux => provRest'_of (rowReg hL hne (hD hux)) (hpass _ hux) (hfrz x hx u hu hux))

/-- `hres_D8_root` at `F3g Crec`. -/
theorem hres_D8_root_F3g {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : QXFinal3.Par)
    {γ : ℝ} (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    {n : ℕ} {r : RowKey''} (hne : (rowBase'' (QXFinal3.F3g Crec P q) par' γ L e n r).Nonempty)
    {D : Set (coords e → ℝ)} (hD : D ⊆ Dr'' (QXFinal3.F3g Crec P q) par' γ L e n r) (S : Finset (coords e))
    (T : Bix → Prop)
    (hTT : ∀ y ∈ D, ∀ j q', Tested (QXFinal3.F3g Crec P q) γ L e r.1 y j q' → T (j, q'))
    (hpair : ∀ y ∈ D, PairIn (QXFinal3.F3g Crec P q) par' γ L e r.1 y)
    (hpass : ∀ y ∈ D, PassL (QXFinal3.F3g Crec P q) par' γ L e r.1 y)
    (hown : ∀ y ∈ D, ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 y (ownAt (QXFinal3.F3g Crec P q) γ L e y))
    (hfrz : ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      ProvRG (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
        (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
          (fun _ _ => false) x (dil S u x))) :
    ∀ x ∈ D, ∀ u : ℝ, 0 < u → dil S u x ∈ D →
      QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (ownAt (QXFinal3.F3g Crec P q) γ L e (dil S u x)) (fun _ _ => false) ∧
        QRS5Z.ProvIn (QXFinal3.F3g Crec P q) par' γ L e r.1 (dil S u x)
          (QPD8b.ringFrz (QXFinal3.F3g Crec P q) par' γ L e r.1 T (ownAt (QXFinal3.F3g Crec P q) γ L e)
            (fun _ _ => false) x (dil S u x)) (fun _ _ => false) :=
  hres_D8_root (QUDRFin.legal_F3g P q hγ) hne hD S T hTT hpair hpass hown hfrz

end Root

/-! ## Non-vacuity of `PassL`: rows with no ring birth -/

section NV
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key}

/-- With no ring birth before the row's clock every zone box is `univ`. -/
theorem Kz_univ_of_noRing {r : RowKey} {y : coords e → ℝ}
    (h : ∀ k q, ¬ Ring F γ L e r y k q) (j : ℕ) : Kz F par' γ L e r y j = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro z
  rw [mem_Kz_iff]
  intro k q hR
  exact absurd hR (h k q)

/-- **`PassL` holds at every row with no ring birth** (non-vacuity of the frozen statement). -/
theorem passL_of_noRing {r : RowKey} {y : coords e → ℝ} (h : ∀ k q, ¬ Ring F γ L e r y k q) :
    PassL F par' γ L e r y := by
  intro k _
  rw [Kz_univ_of_noRing (par' := par') h, Kz_univ_of_noRing (par' := par') h]
  have hc : cellInt Finset.univ (runLD F par' γ L e r (F.D L) y k).Y.st = Finset.univ :=
    Finset.eq_univ_of_forall fun z => QUZ.F.mem_cellInt.2 (Finset.subset_univ _)
  rw [hc, QUZ.zonePassR_univ]

end NV

end QRS5V
