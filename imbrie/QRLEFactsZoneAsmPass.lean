import imbrie.QRLEFactsZoneAsmGen
import imbrie.QUZfDefs
import imbrie.QUZsStep
import imbrie.QUZpPass
import imbrie.I1MSupp

/-! # QRLEFactsZoneAsmPass · the cells given up by the pass of a zone run, from the diameters

For a run state `x` with the triple at the zone `R` and the new zone `M` one overhang `ρ` inside `R`,
the cells given up `Oh` are the cells that miss `M`; `PassS` follows from the diameters of atoms (`Da`),
cells (`Cw`) and selected records (`Dr`), `2 Da + Cw + Dr ≤ ρ`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped BigOperators Classical

namespace QRLE
open QUZp

open PX I1MSupp

variable {L : ℕ}

theorem passS_of_meta (par : I1FRun.Params) (W : I1WRun.WPar) {x : I1WRun.WSt L} {R M : Finset (Fin L)}
    {Da Cw Dr ρ : ℕ} (hzj : ZJ R x) (hbare : QUZ.BareF x.Y.st)
    (hbk : ∀ i, x.Y.st.part.IsBooking (x.Y.st.ord.entry i).book) (hpos : PosIval x.Y.st)
    (htab : ∀ j, (x.Y.st.atom j).IsTable → ∃ c, (x.Y.st.atom j).book = {c}) (hMR : M ⊆ R)
    (hd : QLPass.AllDiam Da x.Y)
    (hcell : ∀ cl, ∀ y ∈ x.Y.st.part.cell cl, ∀ z ∈ x.Y.st.part.cell cl, z.val ≤ y.val + Cw)
    (hrec : ∀ i ∈ Weak.sel W.P x.Y.st, ∀ y ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book,
      ∀ z ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book, z.val ≤ y.val + Dr)
    (hρ : 2 * Da + Cw + Dr ≤ ρ)
    (hreach : ∀ y ∈ M, ∀ z : Fin L, z.val ≤ y.val + ρ → y.val ≤ z.val + ρ → z ∈ R) :
    ∃ Oh, PassS W.P x.Y.st (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st) R M Oh := by
  let Oh : Finset (Fin x.Y.st.part.n) := Finset.univ.filter fun c => Disjoint (x.Y.st.part.cell c) M
  have hOh : ∀ c, c ∈ Oh ↔ Disjoint (x.Y.st.part.cell c) M := by
    intro c; simp [Oh]
  have hAS : ∀ j, ∀ y ∈ x.Y.st.part.phys (x.Y.st.atom j).book, y ∈ I1RLDefs.aSupp x.Y j :=
    fun j y hy => Finset.mem_union_left _ hy
  refine ⟨Oh, passS_comp (par := par) hzj.f hzj.z hbk hpos htab hMR ?_ ?_ ?_ ?_ ?_ ?_⟩
  · -- the cells not inside `R` are given up
    intro c hc
    rw [hOh, Finset.disjoint_left]
    intro y hyc hyM
    obtain ⟨p, hp, hpR⟩ := Finset.not_subset.1 (Finset.mem_filter.1 hc).2
    exact hpR (hreach y hyM p (by have := hcell c y hyc p hp; omega)
      (by have := hcell c p hp y hyc; omega))
  · -- the atoms not inside `R` are given up
    intro j hj c hc
    rw [hOh, Finset.disjoint_left]
    intro y hyc hyM
    obtain ⟨p, hp, hpR⟩ := Finset.not_subset.1 hj
    have hy := x.Y.st.part.cell_subset_phys hc hyc
    exact hpR (hreach y hyM p (by have := hd j y (hAS j y hy) p (hAS j p hp); omega)
      (by have := hd j p (hAS j p hp) y (hAS j y hy); omega))
  · -- the new zone misses the cells given up
    rw [Finset.disjoint_left]
    intro y hyM hyO
    rw [x.Y.st.part.mem_phys, hOh] at hyO
    exact Finset.disjoint_left.1 hyO (x.Y.st.part.mem_cellOf y) hyM
  · intro j src hk
    exact hbare j src hk
  · intro j src i hk hin hout
    exact hzj.j5.ord j src i hk hin hout
  · -- the pad
    intro j src i t hk hsel ht hiR hnd c hc
    refine Finset.mem_union_right _ ((hOh c).2 ?_)
    rw [Finset.disjoint_left]
    intro y hyc hyM
    have hy := x.Y.st.part.cell_subset_phys hc hyc
    obtain ⟨hdg, hsup, hsb⟩ := hbare j src hk
    obtain ⟨s, hs1, hs2⟩ := Finset.not_disjoint_iff.1 hnd
    have hsj := hsb hs1
    have e1 := hd j y (hAS j y hy) s (hAS j s hsj)
    have e2 := hd j s (hAS j s hsj) y (hAS j y hy)
    have hbi : ¬ x.Y.st.part.phys (Weak.tBook x.Y.st i t) ⊆ R := fun h =>
      hiR ((x.Y.st.part.phys_mono (book_sub_tBook x.Y.st i t)).trans h)
    rw [hatC_of_out hbi, x.Y.st.part.phys_union] at hs2
    -- a site `p` off `R` within `Da + Dr + Cw` of `s`
    obtain ⟨p, hpR, hp1, hp2⟩ : ∃ p : Fin L, p ∉ R ∧ p.val ≤ s.val + (Da + Dr + Cw) ∧
        s.val ≤ p.val + (Da + Dr + Cw) := by
      rcases Finset.mem_union.1 hs2 with h | h
      · -- on the booking or on a connector of the shell
        obtain ⟨p, hp, hpR⟩ := Finset.not_subset.1 hiR
        rw [x.Y.st.part.mem_phys] at h
        unfold Weak.tBook at h
        rcases Finset.mem_union.1 h with h | h
        · have hs3 : s ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book := by
            rw [x.Y.st.part.mem_phys]; exact h
          exact ⟨p, hpR, by have := hrec i hsel s hs3 p hp; omega,
            by have := hrec i hsel p hp s hs3; omega⟩
        · obtain ⟨k, hkt, hkb⟩ := (mem_foldr_union _ _ _).1 h
          have hkc := conns_mem ht hkt
          obtain ⟨-, m, hm⟩ := conn_meets (hbk i) hkc
          obtain ⟨u, hu⟩ := x.Y.st.part.cell_nonempty m
          have hu1 : u ∈ x.Y.st.part.phys (x.Y.st.atom k).book :=
            x.Y.st.part.cell_subset_phys (Finset.mem_inter.1 hm).1 hu
          have hu2 : u ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book :=
            x.Y.st.part.cell_subset_phys (Finset.mem_inter.1 hm).2 hu
          have hs4 : s ∈ x.Y.st.part.phys (x.Y.st.atom k).book := by
            rw [x.Y.st.part.mem_phys]; exact hkb
          have f1 := hd k s (hAS k s hs4) u (hAS k u hu1)
          have f2 := hd k u (hAS k u hu1) s (hAS k s hs4)
          exact ⟨p, hpR, by have := hrec i hsel u hu2 p hp; omega,
            by have := hrec i hsel p hp u hu2; omega⟩
      · -- on a cell not inside `R`
        have hc3 := (Finset.mem_filter.1 ((x.Y.st.part.mem_phys).1 h)).2
        obtain ⟨p, hp, hpR⟩ := Finset.not_subset.1 hc3
        have hs5 : s ∈ x.Y.st.part.cell (x.Y.st.part.cellOf s) := x.Y.st.part.mem_cellOf s
        exact ⟨p, hpR, by have := hcell _ s hs5 p hp; omega,
          by have := hcell _ p hp s hs5; omega⟩
    exact hpR (hreach y hyM p (by omega) (by omega))

end QRLE
