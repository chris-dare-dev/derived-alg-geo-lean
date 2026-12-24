/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MITNC-1.1 license, as described in the file LICENSE.md.
-/
import DerivedAlgGeo.RingTheory.LocalRing.LocalSubring

/-!
# Local rings

Extensions of Mathlib's `RingTheory/LocalRing/`, at Mathlib's paths.

## Main definitions

None: this umbrella re-exports its children.

## Main results

* `LocalSubring.exists_le_ringKrullDim_eq_one`: Stacks 00P8.
* `LocalSubring.exists_le_ringKrullDim_eq_one_of_closure_eq_top`: Stacks 00P8 with prescribed
  fraction field.

## Implementation notes

The children import Mathlib only, so the Nagata-ring files can import this root and not the
reverse.

## References

* [Stacks: Tag 00P8](https://stacks.math.columbia.edu/tag/00P8)

## Tags

local ring, local subring
-/
