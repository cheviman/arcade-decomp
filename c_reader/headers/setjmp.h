/* What C's own <setjmp.h> has */
#ifndef C_READER_SETJMP_H
#define C_READER_SETJMP_H
typedef long jmp_buf[32];
int setjmp(jmp_buf where);
_Noreturn void longjmp(jmp_buf where, int value);
#endif
