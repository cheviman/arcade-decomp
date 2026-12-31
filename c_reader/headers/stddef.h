/* What C's own <stddef.h> has */
#ifndef C_READER_STDDEF_H
#define C_READER_STDDEF_H
typedef __SIZE_TYPE__ size_t;
typedef __INTPTR_TYPE__ ptrdiff_t;
#define NULL ((void *)0)
#define offsetof(type, member) __builtin_offsetof(type, member)
#endif
