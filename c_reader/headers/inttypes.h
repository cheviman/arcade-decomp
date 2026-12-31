/* What C's own <inttypes.h> has */
#ifndef C_READER_INTTYPES_H
#define C_READER_INTTYPES_H
#include <stdint.h>
#ifdef C_READER_LONG_64
#define C_READER_64 "l"
#else
#define C_READER_64 "ll"
#endif
#define PRIu64 C_READER_64 "u"
#define PRId64 C_READER_64 "d"
#define PRIx64 C_READER_64 "x"
#define PRIX64 C_READER_64 "X"
#define SCNu64 C_READER_64 "u"
#define SCNx64 C_READER_64 "x"
#define PRIu32 "u"
#define PRId32 "d"
#define PRIx32 "x"
#define PRIX32 "X"
#endif
