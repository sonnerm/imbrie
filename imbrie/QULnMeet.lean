import imbrie.QULnFin
import imbrie.QULjCtx
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPRLT2
import imbrie.QXFinal3

/-! # QULnMeet · `TestRestN.meet` is a theorem (worker QULn)

Round of 2026-12-07 20:00 (extra worker); log `QU_LN_log.md`.

`TestRestN.meet` (QULg's `TestRestR.meet`, QULd's `TestRestD.bvol`, at steps `j ≥ 1`): a birth of the class
history whose box lies in `Q` has `B` meeting `Λ`. QULj found the Type I twin `GateRestD.bvol` FALSE as typed
(an arbitrary admissible history of a row witness may hold a birth outside `Λ`) and proved the positive half
`QULjBvol.guard_meets_vol`: along an `AdmC` history of a completed run from a start at PX clock `1` with the
empty register, a birth whose guard meets `Λ` has `B` meeting `Λ`. For Type II the class history is the
restriction of the ACTUAL history `rHY … j` to `QIv e`, which is `AdmC` for the full run
(`QULgFull.admC_full`), and the key of an actual principal lies in `Λ` (`qIv_in`: `Q_g` is clipped to `Λ`).
Hence (`meet_of_legal`, `meet_F3`) the clause holds, with no box hypothesis, at every capped shell, every
step. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open ImbrieModel PX PX.RS PX.RP QPT2Cat QPT2Cover QPT2Code QPRLT2

namespace QULn

variable {T : T2Par} {F : QPRun.RuleFam} {γ : ℝ}

/-- The left end of the key of an actual record (`regKey` reads `boxG`). -/
theorem key_lo_eq {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx) :
    CD.lo (key F γ ω L j i) + 1 =
      max ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo -
        ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ)) 0 := by
  have h := QULj.boxOf_lo_eq L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i)
    (reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1)
  show (boxG F.bp (F.Pr γ ω) 0 (F.runAt γ ω L j).2 (St F γ ω L j) i).lo - 1 + 1 = _
  rw [sub_add_cancel]
  exact h

/-- The right end of the key of an actual record. -/
theorem key_hi_eq {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx) :
    CD.hi (key F γ ω L j i) =
      max (max ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo -
          ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ)) 0)
        (min ((ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).hi +
          ((reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1 : ℕ) : ℤ)) ((L : ℤ) - 1)) :=
  QULj.boxOf_hi_eq L (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i)
    (reach F.bp (F.Pr γ ω) (St F γ ω L j).k + 1)

/-- The principal's context starts inside `Λ` (positive volume). -/
theorem ctx_lo_le {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx) :
    (ctxG (F.Pr γ ω) (F.runAt γ ω L j).2 (St F γ ω L j) i).lo ≤ (L : ℤ) - 1 := by
  have hL : 0 < L := pos_L i
  obtain ⟨hp1, -⟩ := QULj.preimage_le (F.runAt γ ω L j).2.cells
    (ivOf ((St F γ ω L j).part.phys ((St F γ ω L j).ord.entry i).book))
    (12 * (F.Pr γ ω).a (St F γ ω L j).k)
  obtain ⟨hs1, -⟩ := QULj.snap_le (F.runAt γ ω L j).2.cells
    (ivOf ((St F γ ω L j).part.phys ((St F γ ω L j).ord.entry i).book))
  have h3 := QULj.ivOf_lo_le hL ((St F γ ω L j).part.phys ((St F γ ω L j).ord.entry i).book)
  exact hp1.trans (hs1.trans h3)

/-- **The key of an actual record lies in `Λ`** (positive volume): `0 ≤ (QIv e).lo`, `(QIv e).hi < L`
(`regKey` reads `boxG`, the collared context clipped to `Λ`; the context starts at most at `L − 1`). -/
theorem qIv_in {L : ℕ} {ω : Disorder} {j : ℕ} (i : (St F γ ω L j).ord.idx) :
    0 ≤ (QIv (key F γ ω L j i)).lo ∧ (QIv (key F γ ω L j i)).hi < L := by
  have hL : 0 < L := pos_L i
  have hlo := key_lo_eq i
  have hhi := key_hi_eq i
  have hJ := ctx_lo_le i
  show 0 ≤ CD.lo (key F γ ω L j i) + 1 ∧
    max (CD.lo (key F γ ω L j i) + 1) (CD.hi (key F γ ω L j i)) < L
  omega

/-- **`TestRestN.meet` (and QULg's `TestRestR.meet`, QULd's `TestRestD.bvol`) holds at every capped shell**,
for any rule family with a legal run (`ϑ = 1` near `0`, `τ₀ > 0`), every step, with no box hypothesis. -/
theorem meet_of_legal {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc) (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1)
    (hτ : 0 < F.bp.τ0) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ c : T2Class,
        LocData F γ L ω j (key F γ ω L j i) c → ∀ k, ∀ q ∈ I1OpRun.birthsAt c.hist k,
          (clip L q.2.1).Nonempty := by
  intro L ω j i t hf c hc k q hq
  obtain ⟨β, hβ, -, rfl⟩ := I1TAdm.mem_birthsAt.1 hq
  rw [hc.1] at hβ
  obtain ⟨hβH, hβQ⟩ := I1HistLoc.mem_restrict.1 hβ
  have hA := QULg.admC_full (T := T) h hϑ hτ hf.1 L j
  refine QULj.guard_meets_vol (L := L) rfl hA β hβH ?_
  obtain ⟨h0, h1⟩ := qIv_in (F := F) (γ := γ) (ω := ω) i
  have hm1 := hβQ.1
  have hm2 := hβQ.2
  have hle := (QIv (key F γ ω L j i)).le
  have hSl := β.S.le
  obtain ⟨y, hy0, hyL, hy1, hy2⟩ : ∃ y : ℤ, 0 ≤ y ∧ y < L ∧ β.S.lo ≤ y ∧ y ≤ β.S.hi := by
    rcases le_total β.S.lo (QIv (key F γ ω L j i)).lo with h3 | h3
    · exact ⟨(QIv (key F γ ω L j i)).lo, h0, by omega, h3, hm2⟩
    · exact ⟨β.S.lo, by omega, by omega, le_rfl, hSl⟩
  refine ⟨⟨y.toNat, by omega⟩, ?_⟩
  rw [mem_clip]
  constructor <;> simp only [Int.toNat_of_nonneg hy0] <;> omega

open QXFinal3 in
/-- **At `F3`**, on the range: the clause `meet` holds at every capped shell. -/
theorem meet_F3 (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3 P q).InRange γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3 P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3 P q) γ ω L j).aIdx), CapFail (F3 P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3 P q) γ L ω j (key (F3 P q) γ ω L j i) c → ∀ k, ∀ qb ∈ I1OpRun.birthsAt c.hist k,
          (clip L qb.2.1).Nonempty :=
  meet_of_legal (T := T3 P q) (QXFinal.legal_X _ hγ) (QPConstEx.T2of_ϑ_one _ _ _) (QPConstEx.τT_pos _)

end QULn

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QULn
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

set_option linter.unusedSectionVars false in
open QXFinal3 in
theorem meet_F3g (P : DisorderLaw) (q : Par) {γ : ℝ} (hγ : (F3g Crec P q).InRange γ) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St (F3g Crec P q) γ ω L j).ord.idx)
      (t : ShellIx (St (F3g Crec P q) γ ω L j).aIdx), CapFail (F3g Crec P q) γ L ω j i t → ∀ c : T2Class,
        LocData (F3g Crec P q) γ L ω j (key (F3g Crec P q) γ ω L j i) c → ∀ k, ∀ qb ∈ I1OpRun.birthsAt c.hist k,
          (clip L qb.2.1).Nonempty :=
  meet_of_legal (T := (T3g Crec) P q) (QXFinal.legal_X _ hγ) (QPConstEx.T2ofg_ϑ_one Crec _ _ _) (QPConstEx.τT_pos _)

end QULn
