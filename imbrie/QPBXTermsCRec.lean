import imbrie.QPBXTermsCRun
import imbrie.QPBXM2R
import imbrie.QPBXM3W
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXWO3
import imbrie.QPBXR1
import imbrie.QPBXTermsC
import imbrie.QPBX

/-! # QPBXTermsCRec · REC and WORD for the connector-exposing expansion (package TERMS-C, Y6)

Round QA (2026-12-08), package **TERMS-C**; log `QP_TERMSC_log.md`.

The codes of the connector-exposing expansion are the canonical codes `QPBXW3.toTermC` of the
**shadows** `toL τ` (`QPBXTC.CLEx.toL`). Hence:
* **REC-CC** (`hRecRowsCC`, proved): for every labeled term `τ` of the connector-exposing root under
  the canonical plan, every per-row selection and pivot rule, the kept rows of the record of the code
  of `toL τ` are a permutation of `keptRowsOf (toL τ)`. Route: `keptRows_perm_of_lok` is the body
  of `QPBXM2R.hRecRowsC` for any `LOK` labeled monomial; `LOK (toL τ)` from `CLOK τ`
  (`lok_toL`, `clok_labelingsC_root`).
* **WORD-CC** (`hWordFlowCC`, proved): the codes are word-only (`QPBXM3W.hWordFlowC` at `toL τ`).
* `keptRowsOf (toL τ)` lists the rows of the root, of every exposed colleague shell and of every
  exposed shell inside an exposed connector (DFS through the carrier words). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPT2Code QPBXT QPBXW3

namespace QPBXTC

open QPBXR1 QPBXM2R CLEx

/-- **The record of the canonical code of an `LOK` labeled monomial** has the kept rows of the
monomial, up to a permutation (the body of `QPBXM2R.hRecRowsC`, for any such monomial). -/
theorem keptRows_perm_of_lok (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool) (τ : LEx L) (hl : LOK τ) :
    (QPBX.keptRows F γ L ω j i
        (toTermC (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
          piv τ)).Perm
      (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep τ) := by
  set plusAt := plusRun F γ ω L with hplus
  set val := QPT2RL.actRow F γ L ω with hval
  set e := key F γ ω L j i with he
  set q := CD.lo e + 1 with hq
  set H := locHist F γ L ω j e with hH
  set b := maskBits (F.n γ).τ0 ω q (mQ e) with hb
  let T : Term := toTermC plusAt val keep q piv τ
  have hprog : prog F γ L ω j e T = [Op.push] ++ histOps T.piv q H ++ [Op.pop, Op.mask b] ++
      compile T.flow := rfl
  let s0 : MSt := { init q with stack := [(q, fun _ => false, fun _ => false)] }
  have e0 : execOps [.push] (init q) = some s0 := rfl
  obtain ⟨s1, h1, k1, km, kh, kp⟩ := run_histOps T.piv H q s0 rfl
  have hr1 : s1.rows = [] := (rows_histOps T.piv H q s0 s1 h1).trans rfl
  let s2 : MSt := ⟨q, fun _ => false, fun _ => false, [], s1.mask ∪ sitesOf q b, s1.hist,
    s1.rows, s1.piv⟩
  have e2 : execOps [.pop, .mask b] s1 = some s2 := by
    simp [execOps, QPT2Cat.step, k1, s0, s2]
  obtain ⟨X', hXp, hk0⟩ := flC_spec plusAt val keep τ hl q (fun _ => false) (fun _ _ => rfl)
  have hk : FSpec (flC plusAt val keep τ q fun _ => false).1 (q + 0) (fun _ => false)
      (flC plusAt val keep τ q fun _ => false).2 X' := by
    rw [add_zero]; exact hk0
  have hn := FSpec_node 0 (flC plusAt val keep τ q fun _ => false).1 [] q (fun _ => false) _ _ [] hk
    (fun _ _ _ _ => rfl)
  obtain ⟨s3, h3, -, -, -, -, hro, -, -, -⟩ := hn s2 rfl rfl
  have hrun : execOps (prog F γ L ω j e T) (init q) = some s3 := by
    rw [hprog, execOps_append, execOps_append, execOps_append, e0, Option.bind_some, h1,
      Option.bind_some, e2, Option.bind_some]
    have : compileL [Flow.node 0 Kind.word (flC plusAt val keep τ q fun _ => false).1 []] =
        compile T.flow := by simp [compileL, T, toTermC]
    rw [← this]; exact h3
  have hs2 : s2.rows = [] := hr1
  unfold QPBX.keptRows QPBX.recSt
  show ((execOps (prog F γ L ω j e T) (init q)).getD (init 0)).rows |>.Perm _
  rw [hrun]
  simp only [Option.getD_some]
  rw [hro, hs2]
  simpa using hXp

/-- **REC-CC** (the statement): the codes of the shadows of the connector-exposing terms reproduce
their kept rows up to a permutation. -/
def RecRowsCCStmt : Prop :=
  ∀ (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx) (cut : QPBXM.Note L → Bool) (keep : SInfo L → KRow → Bool)
    (piv : PX.FH.BirthRec → Bool),
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t),
      (QPBX.keptRows F γ L ω j i
          (toTermC (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (CD.lo (key F γ ω L j i) + 1)
            piv (toL τ))).Perm
        (keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) keep (toL τ))

/-- **REC-CC (proved).** -/
theorem hRecRowsCC : RecRowsCCStmt := by
  intro F γ L ω j i t cut keep piv τ hτ
  exact keptRows_perm_of_lok F γ L ω j i keep piv (toL τ)
    (lok_toL τ (clok_labelingsC_root cut F γ ω j i t τ hτ))

/-- **WORD-CC (proved)**: the codes of the shadows are word-only. -/
theorem hWordFlowCC (L : ℕ) (plusAt : ℕ → Config L) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (q : ℤ) (piv : PX.FH.BirthRec → Bool) (τ : CLEx L) :
    WordFlow (toTermC plusAt val keep q piv (toL τ)).flow :=
  QPBXM3W.hWordFlowC L plusAt val keep q piv (toL τ)

end QPBXTC
