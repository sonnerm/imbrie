import imbrie.QULjSel
import imbrie.QUExtSupp
import imbrie.I1ZSkel
import imbrie.I1ZDefs
import imbrie.I1ZInvA
import imbrie.QPRun
import imbrie.QPT1Price
import imbrie.QPRLT1

/-! # QUSupStart · the support start of the canonical start at ANY mask (worker QUSup)

Round of 2026-12-07 21:00 (extra worker `QUSup`). Log: `imbrie/QU_SUP_log.md` §1.

Upstream proves the support start `GF.StartS` of the canonical start `FC.fstartY` only at the sample's
own mask (`GF.startS_fstartY`, through `HypY` and the rule's `WellFormed`). The local run of a row
starts at the FREE mask `maskL e r`, which differs from the local sample's own mask exactly at the
soft-collar points (`QUDRExt.mask_iff_collar`). The clauses of `StartS` are support statements that read
no value: every sector of the prefix acts on the buffer of its visit, the bare terms on their sites, the
bare buffer (J5), diagonal atoms, Hermitian operators, gates one, no table. They hold at every mask:

* `ord_metaYm`, `pos_metaYm`, `pend_metaYm`, `seed_metaYm` (the roster's data are the sector's, at a free
  mask), `pend_seed_le` (a pending sector's visit contains its origin record's, at a free mask);
* **`sinv_startStYm`** (T7's `I1MPass.SInv` of `FC.startStYm` at every mask), `herm_startStYm` (W12);
* **`startS_fstartY_any`**: `GF.StartS (FC.fstartY P n μ ω o L plus)` for EVERY `P n μ ω o L plus`
  (no hypothesis at all);
* **`startSoftStmt`**: QUExt's `StartSoftStmt F par' γ` for every `F par' γ` (unconditional);
  `locRun_start`: the field `start` of `QUGCdRun.LocRunHyp` at every row, input and rule. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUSup

open MBL ImbrieModel PX PX.SB I1ZSkel I1ZDefs I1ZInvA PX.FC
open Birth.Stage (Numerics)

variable {L : ℕ}

/-! ## 1. The roster's data are the sector's, at a free mask -/

section Meta
variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ)

theorem ord_metaYm (i : OrdIdxR (sOutYm P μ o L)) :
    (ordRT _ i).deg = (ordTermYm P n μ ω o L i).degree ∧
      (ordRT _ i).visit = (ordTermYm P n μ ω o L i).visit := by
  have h := sk_eq_iff.mp (QULj.ordTermYm_sk P n μ ω o L i)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem pos_metaYm (i : PosIdxR (sOutYm P μ o L)) :
    (posRT _ i).deg = (posTermYm P n μ ω o L i).degree ∧
      (posRT _ i).visit = (posTermYm P n μ ω o L i).visit := by
  have h := sk_eq_iff.mp (posTermYm_sk P n μ ω o L i)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem pend_metaYm (q : PendIdxR (sOrigsYm P μ o L)) :
    (pendRT _ q).deg = (pendTermYm P n μ ω o L q).degree ∧
      (pendRT _ q).visit = (pendTermYm P n μ ω o L q).visit := by
  have h := sk_eq_iff.mp (QULj.pendTermYm_sk P n μ ω o L q)
  exact ⟨h.1.symm, h.2.1.symm⟩

theorem seedYm_sk (r : Fin (sOrigsYm P μ o L).length) :
    skOf (seedYm P n μ ω o L r) = ((sOrigsYm P μ o L).get r).seed.sk :=
  (origOLYm P n μ ω o L).seed (origIdxYm P n μ ω o L r)

theorem seed_metaYm (r : Fin (sOrigsYm P μ o L).length) :
    ((sOrigsYm P μ o L).get r).seed.deg = (seedYm P n μ ω o L r).degree ∧
      ((sOrigsYm P μ o L).get r).seed.visit = (seedYm P n μ ω o L r).visit := by
  have h := sk_eq_iff.mp (seedYm_sk P n μ ω o L r)
  exact ⟨h.1.symm, h.2.1.symm⟩

/-- **A pending sector's visit contains its origin record's**, at a free mask (`SB.sbs_prun`). -/
theorem pend_seed_le (q : PendIdxR (sOrigsYm P μ o L)) :
    (seedYm P n μ ω o L q.1).visit ≤ (pendTermYm P n μ ω o L q).visit :=
  ((sbs_prun P.χ n (K P) μ P.γ ω o (K P) _ (List.get_mem _ (origIdxYm P n μ ω o L q.1))).2
    (((origOLYm P n μ ω o L).get (origIdxYm P n μ ω o L q.1)).e.symm q.2.1)).1

/-- The anchor of a pending name lies in the buffer of its visit, at a free mask. -/
theorem pend_anchor_mem (n : Numerics) (ω : Disorder) (q : PendIdxR (sOrigsYm P μ o L)) :
    rlo _ q.2.2 ∈ (buf (pendRT _ q).visit : Finset (Fin L)) := by
  have hm0 := rlo_mem L q.2.2
  rw [(pend_metaYm P n μ ω o L q).2]
  rw [(seed_metaYm P n μ ω o L q.1).2] at hm0
  exact sbhp_buf_mono (pend_seed_le P n μ ω o L q) hm0

end Meta

/-! ## 2. The support invariant of the start at a free mask -/

section Inv
variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ) (L : ℕ) (plus : Config L)

/-- **T7's support invariant of the canonical start, at EVERY mask**: every record, pending record and
positive atom on the buffer of its visit (consecutive bookings), bare atoms on their sites, no table, the
bare buffer (J5), every atom diagonal. -/
theorem sinv_startStYm : I1MPass.SInv (startStYm P n μ ω o L plus) where
  ord := fun i => by
    have hm := rlo_mem L i.1.2
    refine ⟨?_, w_booking_buf _ _ hm⟩
    show MFI.SupportedOn ((Partition.single L).phys (buf (ordRT _ i.1).visit))
      (ordTermYm P n μ ω o L i.1).value
    rw [(ord_metaYm P n μ ω o L i.1).2]
    exact w_support_buf _
  pend := fun q => by
    have hm := pend_anchor_mem P μ o L n ω q.1
    refine ⟨?_, w_booking_buf _ _ hm⟩
    show MFI.SupportedOn ((Partition.single L).phys (buf (pendRT _ q.1).visit))
      (pendTermYm P n μ ω o L q.1).value
    rw [(pend_metaYm P n μ ω o L q.1).2]
    exact w_support_buf _
  pos := fun j hp => by
    rcases j with b | i
    · obtain ⟨p, x, α, I0, hk⟩ := hp
      change AtomKind.bare b = AtomKind.pos p x α I0 at hk
      cases hk
    · have hm := rlo_mem L i.1.2
      refine ⟨?_, w_booking_buf _ _ hm⟩
      show MFI.SupportedOn ((Partition.single L).phys (buf (posRT _ i.1).visit))
        (posTermYm P n μ ω o L i.1).value
      rw [(pos_metaYm P n μ ω o L i.1).2]
      exact w_support_buf _
  bare := fun j src hk => by
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.bare src at hk
      cases hk
      refine ⟨bareTerm_supported ω o src, ?_⟩
      exact (Partition.single L).subset_phys_meeting _
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  table := fun j ht => by
    obtain ⟨K, ρ, hk⟩ := ht
    rcases j with b | i
    · change AtomKind.bare b = AtomKind.table K ρ at hk
      cases hk
    · change AtomKind.pos _ _ _ _ = AtomKind.table K ρ at hk
      cases hk
  j5o := fun j src i hk hn => by
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hk
      cases hk
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys (buf (ordRT _ i.1).visit) := hn
      rw [phys_single, (ord_metaYm P n μ ω o L i.1).2] at hn'
      exact w_commute_bare src (ordTermYm P n μ ω o L i.1) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  j5p := fun j src q hk hn => by
    rcases j with b | i'
    · change AtomKind.bare b = AtomKind.bare src at hk
      cases hk
      have hn' : ¬ bareSites src ⊆ (Partition.single L).phys (buf (pendRT _ q.1).visit) := hn
      rw [phys_single, (pend_metaYm P n μ ω o L q.1).2] at hn'
      exact w_commute_bare src (pendTermYm P n μ ω o L q.1) hn'
    · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
      cases hk
  diag := fun j => by
    rcases j with b | i
    · exact bareTerm_isDiag ω o b
    · exact (Prefix.run_diagonal _ _ _ _ _ _ _ _ _ _ (List.get_mem _ _)).1

/-- **W12 of the canonical start, at every mask**: every operator is Hermitian. -/
theorem herm_startStYm : I1WHerm.HermSt (startStYm P n μ ω o L plus) where
  ord := fun i => Prefix.regular_hermitian (ordTermYm P n μ ω o L i.1)
  pend := fun q => Prefix.regular_hermitian (pendTermYm P n μ ω o L q.1)
  atom := fun j => by
    rcases j with b | i
    · exact bareTerm_isHermitian ω o b
    · exact Prefix.regular_hermitian _

/-- **The support start of the canonical start at EVERY mask** (no hypothesis): `GF.StartS`. -/
theorem startS_fstartY_any : GF.StartS (fstartY P n μ ω o L plus) where
  s := sinv_startStYm P n μ ω o L plus
  FA := I1VAlong.FA_of_gates_one _ fun _ => rfl
  herm := herm_startStYm P n μ ω o L plus
  notab := by
    rintro (b | i) ⟨K, ρ, hk⟩ <;> cases hk

end Inv

/-! ## 3. The local run -/

section Local
open QPRun QPT1Price QPRLT1

/-- **QUExt's `StartSoftStmt` holds unconditionally** (every rule family, parameters, coupling). -/
theorem startSoftStmt (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : QUExt.StartSoftStmt F par' γ :=
  fun L _ _ _ _ _ _ _ _ => startS_fstartY_any _ _ _ _ _ L _

/-- **The field `start` of `QUGCdRun.LocRunHyp`** at every row key, input and coupling. -/
theorem locRun_start (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (x : coords e → ℝ) :
    GF.StartS (fstartY (F.Pr γ (ofBox e x)) (F.n γ) (maskL e r) (ofBox e x) 0 L (F.plus L)) :=
  startS_fstartY_any _ _ _ _ _ L _

end Local

end QUSup
