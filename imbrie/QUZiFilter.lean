import imbrie.QUZp2Pass
import imbrie.QPS6eRunZ
import imbrie.I1WRun
import imbrie.I1OpRun
import imbrie.QUZfDefs
import imbrie.QPFRowRing

/-! # QUZiFilter · E1 for the zero-filtered completed run (ghost option (e); block `QUZi` of D2)

Log `imbrie/QU_ZI_log.md`. The filtered run `QPS6eIv.runF` applies, at every clock, a filter `fl k` to the
state after the pass and then the strong step (`QPS6eIv.runF_succ`). For a skeleton zero-filter
(`QPS6eRun.ZeroFilter`: some pending operators replaced by `0`, nothing else touched) the zone bundle
COMMUTES with the filter:

* `zc_setPend`: `ZC V Z` ⟹ `ZC V (setPend Z A)` whenever each `A q` is `0` or the old operator (supports
  and (J5) of `0` are trivial; atoms, gates, partition, register untouched);
* **`zc_runF`**: E1 along `runF` (the hypotheses of `zc_run` with `StepZ` asked at the FILTERED state
  `zS k`). At the identity filter `runF` is `wRunC` (`QPS6eIv.cClockGF_id_iff`'s equation), so this also
  covers the unfiltered run. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZi

open MBL ImbrieModel PX PX.PW PX.RS PX.RP I1WRun I1OpRun QUZ QPFRowRing

variable {L : ℕ}

/-- **The zone bundle survives a zero-filter** (pending operators replaced by `0` or kept). -/
theorem zc_setPend {V : Finset (Fin L)} {Z : GState L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}
    (h : ZC V ⟨Z, F, gt⟩) (A : Z.st.pend.idx → Op L) (hA : ∀ q, A q = 0 ∨ A q = (Z.st.pend.entry q).op) :
    ZC V ⟨setPend Z A, F, gt⟩ := by
  refine ⟨⟨h.s.ord, h.s.ordIn, fun q => ?_, fun q hq => ?_, h.s.atom, h.s.atomIn⟩, h.fa, h.dg,
    ⟨h.j5.ord, fun j src q hk hin hout => ?_⟩, h.tab, h.gap, h.fr⟩
  · show MFI.SupportedOn _ (A q)
    rcases hA q with e | e <;> rw [e]
    · exact IntervalAverage.supportedOn_zero _
    · exact h.s.pend q
  · show MFI.SupportedOn _ (A q)
    rcases hA q with e | e <;> rw [e]
    · exact IntervalAverage.supportedOn_zero _
    · exact h.s.pendIn q hq
  · show Commute _ (A q)
    rcases hA q with e | e <;> rw [e]
    · exact Commute.zero_right _
    · exact h.j5.pend j src q hk hin hout

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist) (fl : ℕ → GState L → GState L)

/-- **The hypotheses of one clock of the filtered zone run** (as `ClockZ`, with `StepZ` at the filtered
state `zS k`). -/
structure ClockZF (K Km : ℕ → Finset (Fin L)) (k : ℕ) : Prop where
  pm : PassMeta (cellInt (K k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st)
    (QPS6eIv.runF par W D ω o Y0 F0 H fl k)
  bare : BareF (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st
  pass : Km k ⊆ zonePassR W.P (cellInt (K k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st)
    (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y
  gate : GateOne (Km k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k)
  step : StepZ W.P (cfg W.par (QPS6eIv.runF par W D ω o Y0 F0 H fl k).Y.st.k) (Km k)
    (QPS6eIv.zS par W D ω o Y0 F0 H fl k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F (birthsAt H k)
  next : K (k + 1) ⊆ QUSv.zoneStep (Km k) (birthsAt H k)

/-- **E1 along the zero-filtered run** (`QUZi.zc_runF`): `ZC (K k)` at every clock `k ≤ N` of `runF`,
and `ZC (Km k)` at every filtered state `zS k`, `k < N`. -/
theorem zc_runF (hϑ : par.ϑ = W.ϑ) (hfl : QPS6eRun.ZeroFilter fl) (K Km : ℕ → Finset (Fin L)) (N : ℕ)
    (h0 : ZC (K 0) (QPS6eIv.runF par W D ω o Y0 F0 H fl 0))
    (hc : ∀ k < N, ClockZF par W D ω o Y0 F0 H fl K Km k) :
    (∀ k ≤ N, ZC (K k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k)) ∧
      (∀ k < N, ZC (Km k) ⟨QPS6eIv.zS par W D ω o Y0 F0 H fl k,
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F, (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt⟩) := by
  have hpass : ∀ k < N, ZC (K k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k) →
      ZC (Km k) ⟨QPS6eIv.zS par W D ω o Y0 F0 H fl k,
        (QPS6eIv.runF par W D ω o Y0 F0 H fl k).F, (QPS6eIv.runF par W D ω o Y0 F0 H fl k).gt⟩ := by
    intro k hk h
    have hp := zc_pass par W h.cellInt (hc k hk).pm (hc k hk).bare (hc k hk).pass (hc k hk).gate
    obtain ⟨A, hA, e⟩ := hfl k (PX.FC.wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k))
    show ZC (Km k) ⟨fl k (PX.FC.wPassC par W (QPS6eIv.runF par W D ω o Y0 F0 H fl k)), _, _⟩
    rw [e]
    exact zc_setPend hp A hA
  have hrun : ∀ k ≤ N, ZC (K k) (QPS6eIv.runF par W D ω o Y0 F0 H fl k) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hck := hc k (by omega)
      have hz := zc_step W D ω o _ par hϑ (hpass k (by omega) (ih (by omega))) hck.step
      rw [QPS6eIv.runF_succ par W D ω o Y0 F0 H fl k]
      exact hz.anti hck.next
  exact ⟨hrun, fun k hk => hpass k hk (hrun k hk.le)⟩

end Run

end QUZi
