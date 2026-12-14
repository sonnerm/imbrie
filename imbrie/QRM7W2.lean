import imbrie.QPBXTCCertYC
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QUNCWin

/-!
# QRM7 W2: `grade_tags` at `F3g`

At a capped shell of `F3g Crec P q` (root grade `n`), every copy of every term of the cut (a fortiori
every surviving term, `lEvalC τ ≠ 0`) has grade `≤ n`, for every cut.  Port of
`QUFinAudTC.grade_sel_lt_root_F3` and `QUNCWin.grade_tags`: the proofs only use that the grade
thresholds of `F3g` are `QPConstEx.aT` (the family `FX ρ₀ ε` has the `FT` thresholds whatever `ε`).
-/

open scoped Classical Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT

namespace QRM7
open QPBXTC QPBXTC.CLEx QPBXTCCertYC QUNCWin

variable {L : ℕ} {Crec : QRPC.ConstRec} {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}

/-- **W2a (port of `grade_sel_lt_root_F3`)**: at a capped shell of `F3g`, a record selected at an
earlier step has grade below the root's. -/
theorem w2_grade_sel_lt_root {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {j' : ℕ} (hj : j' < j)
    {g : (St (QXFinal3.F3g Crec P q) γ ω L j').ord.idx}
    (hg : g ∈ Weak.sel ((QXFinal3.F3g Crec P q).Pr γ ω) (St (QXFinal3.F3g Crec P q) γ ω L j')) :
    ((St (QXFinal3.F3g Crec P q) γ ω L j').ord.entry g).grade <
      grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  have h1 := QUFinAudTC.grade_lt_of_sel hg
  have h2 := PX.ST.sel_grade_ge ((QXFinal3.F3g Crec P q).Pr γ ω)
    (St (QXFinal3.F3g Crec P q) γ ω L j) i hf.2.2.1
  have hk : (St (QXFinal3.F3g Crec P q) γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ j
  have hk' : (St (QXFinal3.F3g Crec P q) γ ω L j').k = 1 + j' := runStW_clock _ _ _ _ _ _ j'
  rw [hk'] at h1
  rw [hk] at h2
  have hmono : ((QXFinal3.F3g Crec P q).Pr γ ω).a (1 + j' + 1) ≤
      ((QXFinal3.F3g Crec P q).Pr γ ω).a (1 + j) := by
    show QPConstEx.aT (1 + j' + 1) ≤ QPConstEx.aT (1 + j)
    exact QPConstEx.aT_strictMono.monotone (by omega)
  show _ < ((St (QXFinal3.F3g Crec P q) γ ω L j).ord.entry i).grade
  omega

/-- **W2 (`grade_tags` at `F3g`)**: at a capped shell of `F3g Crec P q`, every row (copy) of every
labeling of the root has grade at most the root grade `n`, for every cut. -/
theorem grade_tags_F3g {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) (cut : Note L → Bool)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t),
      ∀ p ∈ shellRows plusAt val (toL τ), p.1.grade ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  intro τ hτ p hp
  have hinner : ∀ σ κ0 k nums, SelSh (QXFinal3.F3g Crec P q) γ ω L j σ κ0 k nums →
      GradeLe (grade (QXFinal3.F3g Crec P q) γ ω L j i) σ κ0 k nums := by
    rintro σ κ0 k nums ⟨j', hj', i', t', rfl, hi'⟩
    exact (w2_grade_sel_lt_root hf hj' hi').le
  have hroot : QPBXTCStruct.RT (GradeLe (L := L) (grade (QXFinal3.F3g Crec P q) γ ω L j i))
      (texShellAtC (QXFinal3.F3g Crec P q) γ ω L j i t) :=
    ⟨le_rfl, rt_mono hinner _ ((rtp_selSh (QXFinal3.F3g Crec P q) γ ω L j).ord i), fun _ => trivial⟩
  have hclt := QPBXTCStruct.labelingsC_clt _ cut _ hroot τ hτ
  have hall : QPBXTCRows.CAll
      (fun σ : SInfo L => σ.grade ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i) τ :=
    QPBXTCSel.cAll_of_clt (Sh := GradeLe (L := L) (grade (QXFinal3.F3g Crec P q) γ ω L j i))
      (SO := fun σ : SInfo L => σ.grade ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i)
      (fun σ κ0 k nums h => h) τ hclt
  exact (QPBXTCRows.shellRows_toL plusAt val _ τ hall p hp).1

/-- **W2, surviving-term form**: for `τ ∈ ltYCx F γ cut L ω j i t` with `lEvalC τ ≠ 0`, every copy
(`tagged` entry) has grade `≤ n`, for every cut. -/
theorem grade_tags_ltYCx_F3g (cut : QPBXTCStop.CutFam (QXFinal3.F3g Crec P q) γ) {ω : Disorder} {j : ℕ}
    {i : (St (QXFinal3.F3g Crec P q) γ ω L j).ord.idx}
    {t : ShellIx (St (QXFinal3.F3g Crec P q) γ ω L j).aIdx}
    (hf : CapFail (QXFinal3.F3g Crec P q) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ QPBXTCStop.ltYCx (QXFinal3.F3g Crec P q) γ cut L ω j i t) (_hne : lEvalC τ ≠ 0)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ x ∈ tagged plusAt val (toL τ), x.1.grade ≤ grade (QXFinal3.F3g Crec P q) γ ω L j i := by
  intro x hx
  obtain ⟨p, hp, he⟩ := mem_tagged hx
  rw [← he]
  exact grade_tags_F3g hf (cut L ω j i t) plusAt val τ hτ p hp

end QRM7
