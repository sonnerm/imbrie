import imbrie.QRCol0Roster
import imbrie.QUSwCover0
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.QPRun

/-! # QRCol0Chain · `QUSw.Chain0` proved (D1)

Round of 2026-12-09, item `QRCol0`. Log: `QR_COL0_log.md`.

`QUSw.Chain0 F par' γ L e ω μ H` (fact (1) behind `QUSup.Cover0`): every interval `V` of the volume that is
hard in `μ` and shorter than `a_2` is the visit of a positive atom of the start or of a SELECTED ordinary record
of the start, booked on `buf V`. It is a statement about the canonical start at the free mask `μ`, and its
second alternative is proved here for every such `V`, with no hypothesis beyond `2 ≤ a_1 < a_2`:
the word of depth `d − 1` over `V` of `QRCol0Roster` (`d = max(|V|, a_1)`, generators at the hard leaves of
`V`) is a live term of the roster of the prefix output, of degree `d ∈ [a_1, a_2)`, hence a selected record
(`Weak.selSet`: grade in `[a_1, a_2)` at PX clock `1`).

* `chain0_of`: `Chain0` for every `F`, `par'`, `γ`, `L`, `e`, `ω`, `μ`, `H`, from `2 ≤ a_1 < a_2`.
* `chain0_F3`: the same at `F3` (`a_1 = 40`, `a_2 = 72`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QRCol0

open MBL ImbrieModel PX PX.PW PX.RS PX.SB PX.FC I1ZRoster I1ZDefs I1YDefs QPRun
open Birth.Geometry (Ival)

variable {L : ℕ}

/-- **`Chain0`, second alternative, at the canonical start at a free mask**: for a hard interval `V = [a, a + T]`
of the volume with `T + 1 < a_2` there is a selected ordinary record of the start with visit `V`
and booking `buf V`. -/
theorem sel_record_of_hard (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder)
    (plus : Config L) (h1 : 2 ≤ P.a 1) (h12 : P.a 1 < P.a 2) {a : ℤ} {T : ℕ} (ha : 0 ≤ a)
    (hb : a + T < (L : ℤ)) (hh : ∀ y : ℤ, a ≤ y → y ≤ a + T → μ (0 + y) = true)
    (hT : T + 1 < P.a 2) :
    ∃ i ∈ Weak.sel P (startStYm P n μ ω 0 L plus),
      (startStYm P n μ ω 0 L plus).part.phys ((startStYm P n μ ω 0 L plus).ord.entry i).book =
        buf (⟨a, T⟩ : Ival) := by
  have hK : 1 ≤ K P := by unfold K; omega
  have hKa : K P + 1 = P.a 1 := by unfold K; omega
  obtain ⟨d, hd⟩ : ∃ d, d = max (T + 1) (P.a 1) := ⟨_, rfl⟩
  have hd1 : K P + 1 ≤ d := by omega
  have hd2 : T + 1 ≤ d := by omega
  have hd3 : d < P.a 2 := by omega
  obtain ⟨j, hj⟩ : ∃ j : (ordFamR (yOut P μ 0 L)).idx,
      Live (⟨a, T⟩ : Ival) d ((ordFamR (yOut P μ 0 L)).term j) :=
    inOrd_yRun (N := K P) (mask := μ) (o := 0) (L := L) hK hd1 hd2 ha hb hh (K P) hK le_rfl
  have hkeep : KeepZ ((ordFamR (yOut P μ 0 L)).term j) := by
    show ∃ y : Fin L, (y.val : ℤ) = ((ordFamR (yOut P μ 0 L)).term j).visit.lo
    rw [hj.1]
    exact ⟨⟨a.toNat, by omega⟩, by show ((a.toNat : ℕ) : ℤ) = a; omega⟩
  have hwt : ((ordFamR (yOut P μ 0 L)).term j).wt ≠ 0 := ne_of_gt hj.2.2
  let i : (startStYm P n μ ω 0 L plus).ord.idx := ⟨⟨j, hkeep⟩, hwt⟩
  have hgrade : ((startStYm P n μ ω 0 L plus).ord.entry i).grade = d := by
    show ((ordFamR (yOut P μ 0 L)).term j).deg = d
    exact hj.2.1
  refine ⟨i, ?_, ?_⟩
  · rw [WeakA.mem_sel_iff P (QULj.gf_startStYm P n μ ω 0 L plus)]
    refine ⟨?_, ?_⟩
    · show P.a 1 ≤ _
      rw [hgrade]
      omega
    · show _ < P.a (1 + 1)
      rw [hgrade]
      exact hd3
  · show (Partition.single L).phys (buf ((ordFamR (yOut P μ 0 L)).term j).visit) = _
    rw [PX.phys_single, hj.1]
    rfl

/-- **`QUSw.Chain0` from `2 ≤ a_1 < a_2`** (any rule family, any history, any sample). -/
theorem chain0_of (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (ω : Disorder)
    (μ : ℤ → Bool) (H : I1Hist.Hist) (h1 : 2 ≤ (F.Pr γ ω).a 1) (h12 : (F.Pr γ ω).a 1 < (F.Pr γ ω).a 2) :
    QUSw.Chain0 F par' γ L e ω μ H := by
  intro V hV0 hV1 _ _ hhard hlen
  right
  have hV : V = ⟨V.lo, V.span⟩ := rfl
  have hVhi : V.hi = V.lo + V.span := rfl
  have hlen' : V.span + 1 < (F.Pr γ ω).a 2 := hlen
  obtain ⟨i, hi, hb⟩ := sel_record_of_hard (F.Pr γ ω) (F.n γ) μ ω (F.plus L) h1 h12 (a := V.lo) (T := V.span)
    hV0 (by omega) (fun y hy1 hy2 => hhard y hy1 (by omega)) hlen'
  refine ⟨i, hi, ?_⟩
  rw [← hV] at hb
  exact hb

/-- **`Chain0` at `F3`**: `a_1 = 40`, `a_2 = 72`. -/
theorem chain0_F3 (P : DisorderLaw) (q : QXFinal3.Par) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key)
    (ω : Disorder) (μ : ℤ → Bool) (H : I1Hist.Hist) :
    QUSw.Chain0 (QXFinal3.F3 P q) par' γ L e ω μ H :=
  chain0_of _ par' γ L e ω μ H (by show 2 ≤ QPConstEx.aT 1; decide)
    (by show QPConstEx.aT 1 < QPConstEx.aT 2; decide)

end QRCol0
