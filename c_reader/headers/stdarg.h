/* What C's own <stdarg.h> has */
#ifndef C_READER_STDARG_H
#define C_READER_STDARG_H
typedef struct c_reader_va_list { void *at; } va_list;
void c_reader_va(va_list *list);
#define va_start(list, last) ((void)(last), c_reader_va(&(list)))
#define va_end(list) c_reader_va(&(list))
#define va_copy(to, from) ((to) = (from))
#endif
