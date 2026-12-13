/*
 * The single-threaded atomic scope for `lib/nss.c`.
 *
 * The pinned profile builds with gcc, whose `<stdatomic.h>` expands
 * `atomic_load`, `atomic_store` and `atomic_flag_test_and_set` into the
 * `__atomic_*` compiler builtins. Clang rejects the bool form on `_Atomic
 * _Bool` and prints the rest as `AtomicExpr`, which the Clang importer refuses
 * (`RecoveryExpr`/`AtomicExpr` are explicit import refusals). The world model
 * has one thread, so an atomic object is an ordinary object: this shim includes
 * `<stdatomic.h>` first (so the source's own include is a no-op), removes the
 * three macros, and redefines them as byte accesses to the same storage. The
 * `atomic_flag` object is one byte and is set and tested through its object
 * representation; the `atomic_bool` object is one byte loaded and stored as
 * false/true.
 *
 * This is a recorded scope, not a claim about a concurrent implementation:
 * `tests/newuidmap/refinement/admission/scope.tsv` names it and the admission
 * page states it. Preprocessing with gcc and the build's own include flags is
 * the pinned method; see `run.sh --import`.
 */
#include <stdatomic.h>

#undef atomic_load
#define atomic_load(p) ((*(volatile unsigned char *)(p)) != 0)

#undef atomic_store
#define atomic_store(p, v) (*(volatile unsigned char *)(p) = (unsigned char)((v) != 0))

#undef atomic_flag_test_and_set
#define atomic_flag_test_and_set(p)                                          \
  ({                                                                         \
    unsigned char _omp_atomic_old = *(volatile unsigned char *)(p);          \
    *(volatile unsigned char *)(p) = 1;                                      \
    _omp_atomic_old != 0;                                                    \
  })
