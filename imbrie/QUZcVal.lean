import imbrie.QUSvCons
import imbrie.I1RLDefs
import imbrie.I1QNat
import imbrie.I1RPShell
import imbrie.I1RPAcc
import imbrie.I1RPVal
import imbrie.I1JPass
import imbrie.QLShell
import imbrie.QLPass

/-! # QUZcVal · the value hypotheses of one pass in zone form (consumer (a) of `QU_PLAN_COLLAR.md` §5)

Block `QUZc`, round D2 (2026-12-08). Log: `imbrie/QU_ZC_log.md`.

`QLRun.ValSt` / `QLPass.ValIn` carry the GLOBAL support fields `osup` (ordinary records), `asup`, `asup'`
(atoms of both states): false at a collar defect (S1/mechanism C of `QU_PLAN_COLLAR.md`). Their readers are
`QLShell.Ahat_eq` and `QLPass.Aghat_supp` (the record `g` of a principal BOOKED INSIDE `K`: exact support
of `g`) and `QLPass.comm_D_eq` (atoms booked off a set `S ⊆ K`: a support disjoint from `S`).
Both follow from `QUSv.ZInv` at a zone containing `K`.

* `ValStZ`, `ValInZ`: the zone form (fields `osup`, `asup`, `asup'` replaced by `QUSv.ZInv Zn Y.st`,
  `QUSv.ZInv Zn' Y'.st` and `K ⊆ Zn`, `K ⊆ Zn'`); `ValStZ.valIn`, `ValStZ.of_exact`.
* copies of `QLPass.Ahat_shellE`, `Aghat_eq`, `Aghat_supp`, `comm_D_eq`, `R_eq` and of the chain of
  `QLWords` (`Ahat_eAccK`, `val_owv`, `val_oword`, `val_res`, `val_pwd`, `val_qword`, `eTot_val`,
  `passVal`, `passVal_near`), each with the hypothesis `ValIn` replaced by `ValInZ` and the one
  line that read a dropped field replaced by its `ZInv` form. Statements otherwise as upstream.

Upstream versions copied: see the log (commit of `QLPass.lean`, `QLWords.lean`). -/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical Matrix.Norms.L2Operator

namespace QUZ.C

open MBL ImbrieModel PX PX.PW I1RLDefs I1QNat I1RPShell I1RPAcc I1RPVal I1JPass QLShell QLPass

variable {L : ℕ}

/-! ## 1. The hypotheses -/

/-- **`QLPass.ValIn` in zone form**: the global supports `osup`, `asup`, `asup'` are replaced by the zone
invariants `ZInv Zn Y.st`, `ZInv Zn' Y'.st` and the inner box `K` lying in both zones. -/
structure ValInZ (P P' : Params) (K : Finset (Fin L)) {K' : Finset (Fin L)} {Y Y' : GState L}
    (e : LocIso K' Y Y') (Zn Zn' : Finset (Fin L)) : Prop where
  val : ValAgree e
  sv : SameVal P P'
  z : QUSv.ZInv Zn Y.st
  z' : QUSv.ZInv Zn' Y'.st
  hK : K ⊆ Zn
  hK' : K ⊆ Zn'
  clos : AllClos K K' Y
  clos' : AllClos K K' Y'
  rq : ∀ g : OSub K' Y, Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
    P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

/-- **`QLRun.ValSt` in zone form** (`QU_PLAN_COLLAR.md` §5 (a)). `Zn`, `Zn'` are the zones of the two
states, `K` the inner box of the pass, `K'` the outer one. The plan asks `K' ⊆ Zn`; only `K ⊆ Zn` is read
(the principal and its layer lie in `K`), which is weaker since `K ⊆ K'` in every use. -/
structure ValStZ (P P' : Params) (K K' Zn Zn' : Finset (Fin L)) (Y Y' : GState L) : Prop where
  sv : SameVal P P'
  z : QUSv.ZInv Zn Y.st
  z' : QUSv.ZInv Zn' Y'.st
  hK : K ⊆ Zn
  hK' : K ⊆ Zn'
  clos : AllClos K K' Y
  clos' : AllClos K K' Y'
  rq : ∀ (e : LocIso K' Y Y') (g : OSub K' Y), Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K →
    P'.rq L Y'.st.part (Y'.st.ord.entry (e.eo g).1).book Y'.st.k =
      P.rq L Y.st.part (Y.st.ord.entry g.1).book Y.st.k

theorem ValStZ.valIn {P P' : Params} {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L}
    (h : ValStZ P P' K K' Zn Zn' Y Y') (e : LocIso K' Y Y') (hv : ValAgree e) :
    ValInZ P P' K e Zn Zn' :=
  ⟨hv, h.sv, h.z, h.z', h.hK, h.hK', h.clos, h.clos', h.rq e⟩

/-- **`ValSt` gives `ValStZ`** at any zones carrying the zone invariant and holding `K` (the three dropped
fields `osup`, `asup`, `asup'` are not used: this is the non-vacuity witness of `ValStZ`; at zone `univ`
it is `ValStZ.of_valSt_univ`). -/
theorem ValStZ.of_valSt {P P' : Params} {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L}
    (h : QLRun.ValSt P P' K K' Y Y') (hs : QUSv.ZInv Zn Y.st) (hs' : QUSv.ZInv Zn' Y'.st)
    (hK : K ⊆ Zn) (hK' : K ⊆ Zn') : ValStZ P P' K K' Zn Zn' Y Y' :=
  ⟨h.sv, hs, hs', hK, hK', h.clos, h.clos', h.rq⟩

theorem ValStZ.of_valSt_univ {P P' : Params} {K K' : Finset (Fin L)} {Y Y' : GState L}
    (h : QLRun.ValSt P P' K K' Y Y') (hs : QUSv.ZInv Finset.univ Y.st)
    (hs' : QUSv.ZInv Finset.univ Y'.st) : ValStZ P P' K K' Finset.univ Finset.univ Y Y' :=
  ValStZ.of_valSt h hs hs' (Finset.subset_univ _) (Finset.subset_univ _)

/-- **Witness that the zone form is met at every pair of exact states**: states with the exact supports
(`SInv`, `TabSupp`, e.g. the start) satisfy `ZInv` at every zone, so `ValSt`'s dropped fields give
`ValStZ` at ANY zones (`QUSv.ZInv.of_exact`); the zone form is therefore implied by `ValSt` plus exact
supports at every `K`, `K'`, and is strictly weaker (it does not ask the supports off the zones). -/
theorem ValStZ.of_exact {P P' : Params} {K K' : Finset (Fin L)} {Y Y' : GState L}
    (h : QLRun.ValSt P P' K K' Y Y') (Zn Zn' : Finset (Fin L)) (hKZ : K ⊆ Zn) (hKZ' : K ⊆ Zn')
    (hY : I1MPass.SInv Y.st) (ht : QUDRSupp.TabSupp Y.st) (hY' : I1MPass.SInv Y'.st)
    (ht' : QUDRSupp.TabSupp Y'.st) : ValStZ P P' K K' Zn Zn' Y Y' :=
  ⟨h.sv, QUSv.ZInv.of_exact hY ht Zn, QUSv.ZInv.of_exact hY' ht' Zn', hKZ, hKZ', h.clos, h.clos', h.rq⟩

section Reads
variable {P P' : Params} {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {e : LocIso K' Y Y'}

/-- The exact support of a record booked inside `K` (what `ValIn.osup` is read for). -/
theorem ValInZ.osup_in (h : ValInZ P P' K e Zn Zn') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry g.1).book) (Y.st.ord.entry g.1).op :=
  h.z.ordIn g.1 (hg.trans h.hK)

end Reads

/-! ## 2. `QLPass`: shells, `[A, D]`, residual -/

section Shells
variable {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}

/-- **`QLPass.Ahat_shellE`** in zone form. -/
theorem Ahat_shellEZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (h : ValInZ P P' K e Zn Zn') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K)
    (t : {t // t ∈ Weak.shells Y.st g.1}) :
    Weak.Ahat P' Y'.st (e.eo g).1 (shellE e hb hb' hcl hcl' g hg t).1 = Weak.Ahat P Y.st g.1 t.1 := by
  obtain ⟨u, h1, h2⟩ := shellE_val e hb hb' hcl hcl' g hg t
  rw [h1, h2]
  exact Ahat_eq e h.val hm h.sv hb hb' g (h.osup_in g hg) (allClos_mono h.clos hg)
    (allClos_mono h.clos' hg) (win_eq e h.sv g (h.rq g hg)) u
    (by rw [← h1]; exact (mem_shells_iff _ _ _).1 t.2)

/-- **`QLPass.Aghat_eq`** in zone form. -/
theorem Aghat_eqZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y')
    (hcl : PosClos K K' Y) (hcl' : PosClos K K' Y') (h : ValInZ P P' K e Zn Zn') (g : OSub K' Y)
    (hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K) :
    Weak.Aghat P' Y'.st (e.eo g).1 = Weak.Aghat P Y.st g.1 := by
  unfold Weak.Aghat Weak.acc
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort (Weak.shells Y.st g.1),
    ← Finset.sum_coe_sort (Weak.shells Y'.st (e.eo g).1)]
  symm
  apply Fintype.sum_equiv (shellE e hb hb' hcl hcl' g hg)
  intro t
  obtain ⟨-, -, -, h4⟩ := shellE_data (P := P) (P' := P') e hm hb hb' hcl hcl' g hg t
  rw [Ahat_shellEZ e hm hb hb' hcl hcl' h g hg t]
  by_cases ha : Weak.Accepted P Y.st g.1 t.1
  · simp only [ha, h4.2 ha, ↓reduceIte]
  · simp only [ha, mt h4.1 ha, ↓reduceIte]

/-- **`QLPass.Aghat_supp`** with the record support asked at `g` only (the original asks it for every
record, `hos : ∀ i`, and reads it at `g`). -/
theorem Aghat_suppZ (P : Params) (hb : Book Y) (g : Y.st.ord.idx)
    (hos : MFI.SupportedOn (Y.st.part.phys (Y.st.ord.entry g).book) (Y.st.ord.entry g).op) :
    MFI.SupportedOn (Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g).book)) (Weak.Aghat P Y.st g) :=
  by
  unfold Weak.Aghat
  apply IntervalAverage.SupportedOn.sum'
  intro t ht
  have hts : t ∈ Weak.shells Y.st g := (Finset.mem_filter.1 ht).1
  have hc : ∀ j ∈ t.conns, PV.IsIval (Y.st.atom j).book := by
    intro j hj
    have hcn := conn_of_admQ ((mem_shells_iff _ _ _).1 hts) j hj
    exact (hb.pos j (conn_meets (hb.ord g) hcn).1).2
  have hA := I1MSupp.A_supp P t (hb.ord g) hos hc
  have hA' := supp_mono hA (Y.st.part.phys_mono (I1MSupp.tBook_sub_layer (hb.ord g) hts))
  unfold Weak.Ahat
  exact fun j hj Q => (hA' j hj Q).smul_right _

/-- **`QLPass.comm_D_eq`** from the zone invariants (`QUSv.comm_D_sub_zinv`): `S` inside both zones. -/
theorem comm_D_eqZ {S : Finset (Fin L)} (e : LocIso K' Y Y') (hv : ValAgree e)
    (hz : QUSv.ZInv Zn Y.st) (hz' : QUSv.ZInv Zn' Y'.st) (hS : S ⊆ Zn) (hS' : S ⊆ Zn')
    (hc : AllClos S K' Y) (hc' : AllClos S K' Y') {A : Op L} (hA : MFI.SupportedOn S A) :
    PX.comm A Y'.st.D = PX.comm A Y.st.D := by
  rw [QUSv.comm_D_sub_zinv Y hz hS hc hA, QUSv.comm_D_sub_zinv Y' hz' hS' hc' hA]
  have key : ∀ (i1 : Fintype (ASub K' Y')) (i2 : Fintype (ASub K' Y)),
      (@Finset.univ _ i1).sum (fun j' : ASub K' Y' => PX.comm A (Y'.st.atom j'.1).op) =
        (@Finset.univ _ i2).sum (fun j : ASub K' Y => PX.comm A (Y.st.atom j.1).op) := by
    intro i1 i2
    exact Fintype.sum_equiv e.ea.symm _ _ (fun j' => by
      have h2 := hv.atom (e.ea.symm j')
      rw [Equiv.apply_symm_apply] at h2
      rw [h2])
  exact key _ _

end Shells

/-! ## 3. The residual of a short principal -/

section Res
variable {K K' Zn Zn' : Finset (Fin L)} {Y Y' : GState L} {P P' : Params}
  {lng : Y.st.ord.idx → Prop} {lng' : Y'.st.ord.idx → Prop}

/-- **`QLPass.R_eq`** in zone form. -/
theorem R_eqZ (e : LocIso K' Y Y') (hm : SameMeta P P') (hb : Book Y) (hb' : Book Y') (hcl : PosClos K K' Y)
    (hcl' : PosClos K K' Y') (h : ValInZ P P' K e Zn Zn') (g : OSub K' Y)
    (hbase : Y.st.part.phys (Weak.base Y.st g.1) ⊆ K) (hl : lng' (e.eo g).1 ↔ lng g.1) :
    R P' Y'.st lng' (e.eo g).1 = R P Y.st lng g.1 := by
  unfold R
  by_cases hlg : lng g.1
  · simp only [hlg, hl.2 hlg, ↓reduceIte]
    exact h.val.ord g
  · simp only [hlg, mt hl.1 hlg, ↓reduceIte]
    have hg : Y.st.part.phys (Y.st.ord.entry g.1).book ⊆ K := (book_sub_base Y g.1).trans hbase
    have hlay : Y.st.part.phys (Weak.layer Y.st (Y.st.ord.entry g.1).book) ⊆ K :=
      (Y.st.part.phys_mono (I1MSupp.layer_sub_base Y.st g.1)).trans hbase
    rw [goff_eq e h.val g, Aghat_eqZ e hm hb hb' hcl hcl' h g hg,
      comm_D_eqZ e h.val h.z h.z' (hlay.trans h.hK) (hlay.trans h.hK')
        (allClos_mono h.clos hlay) (allClos_mono h.clos' hlay)
        (Aghat_suppZ P hb g.1 (h.osup_in g hg))]

end Res

end QUZ.C
