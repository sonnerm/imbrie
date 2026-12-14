import imbrie.CrowdedRunInvariant
import imbrie.CrowdedSpan
import imbrie.RecordStageGeometry

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Records (Clock)
variable {d : Setup} {L : ℕ} {u : Disorder}

theorem Producer.Deferred.open_span_safe (u : Disorder) (M : ℕ)
    (t : Producer.Deferred d L) (h : t.SpanSafe u) :
    (t.openAt u M).2.SpanSafe u := by
  induction t with
  | zero | series => exact h
  | add a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | rotate gs j t ih =>
      have old := ih h.2
      have xspan := t.open_term_span u M h.2
      have layer (m : ℕ) : ∀ x ∈ Producer.expansion u j gs (t.openAt u M).1 m,
          ScaleRun.SpanBound (x.term u) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        simpa [ScaleRun.SpanBound, Occ.weighted, Prefix.scale] using
          layer_term_span u j gs (t.openAt u M).1 m
            (fun g hg => h.1 g hg) xspan y hy
      exact ⟨fun m x hx => layer m x hx, ⟨h.1, old⟩⟩

def spanRules (d : Setup) (L : ℕ) (u : Disorder) (hL : 0 < L) : Rules d L u where
  reg x := x.data.supp.ival.len ≤ 3 * x.data.paid
  generator x := x.data.supp.ival.len ≤ 3 * x.data.paid
  pre t := t.SpanSafe u
  exposed t M h := by
    refine ⟨?_, Producer.Deferred.open_span_safe u M t h⟩
    intro x hx
    exact occ_word_span (x := x) u hL (t.open_term_span u M h x hx)
  promoted _ h := h
  scaled _ _ h := h
  attached g x c w t hj hg hx := by
    exact RecordStage.Words.bracket_span g x c w t hj hg hx
  split _ _ _ _ _ h := ⟨h,h⟩
  shells s β k a x hc hx hb z hz := by
    let p := Stage.principal s β k a x
    have inner : p.inner.len ≤ 3 * p.source.paid := by
      simpa [p, Stage.principal, Principal.inner] using hx
    have bank : ∀ C ∈ p.bank, C.supp.ival.len ≤ 3*C.paid := by
      intro C hC
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hC
      exact hb y hy
    obtain ⟨⟨⟨l,r,key⟩,_⟩,_,rfl⟩ := List.mem_map.mp hz
    have tri := p.triad_span l r key inner bank
    have h : p.crowded = true := hc
    simpa only [Principal.capped,h,↓reduceIte] using tri

theorem Volume.run_span (d : ScaleRun.Volume.Params) (C : ℝ) (L k : ℕ)
    (hL : 0 < L) :
    (spanRules (setup d C) L d.ω hL).Holds (state (run d C L k)) := by
  apply Rules.run
  let mask := Birth.Stage.hardMask d.n.τ0 d.ω
  have safe := producer_deferred_safe (d := setup d C) mask d.ω L
    (d.scale 1-1) (d.scale 0-1)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact (prefix_output_span (d := setup d C) mask d.ω L (d.scale 1-1)
      (d.scale 0-1) hL).1 v hv
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact (prefix_output_span (d := setup d C) mask d.ω L (d.scale 1-1)
      (d.scale 0-1) hL).2 v hv
  · exact safe

end ImbrieModel.CrowdedRun
